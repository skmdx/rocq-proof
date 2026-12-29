"""Short-lived project sessions for incremental diagnostics and goal queries."""

import argparse
import errno
import fcntl
import hashlib
import json
import os
import secrets
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
from collections.abc import Iterator, Sequence
from contextlib import ExitStack, contextmanager
from pathlib import Path

import rocq_proof as proof
from rocq_diagnostics import (
    ProofError, RocqTimeout, admitted_note, annotate_context_hints, annotate_types, bounded,
    compact_diagnostic_universes, concise_error, dedup_environment, diagnostic_hints,
    format_pending_proof, render_goals,
    render_selected_goals,
)
from rocq_recovery import (
    compact_signature, count_admitted, format_timeout_command, pending_proof_name,
    should_attach_signature, source_hints, subsequent_errors, timeout_context,
)
from rocq_rpc import Document, deadline, open_document
from rocq_source import SENTENCE_END, probe_offset, strip_comments_and_strings, unclosed_scopes


IDLE_TIMEOUT = 1800
ABOUT_TIMEOUT = 5.0


def settings() -> str:
    paths = [os.getenv(key) for key in ("COQPATH", "ROCQPATH", "COQLIB", "ROCQCORELIB", "OCAMLPATH")]
    for name in ("rocq", "rocq-lsp"):
        executable = shutil.which(name)
        if not executable:
            raise ProofError(f"{name} is not on PATH")
        path = Path(executable).resolve()
        paths.append(f"{path}:{path.stat().st_mtime_ns}")
    return hashlib.sha256(repr(paths).encode()).hexdigest()


def first_error(result: dict) -> dict | None:
    return next((issue for issue in result["diagnostics"] if issue["severity"] == "error"), None)


def sentence_prefix_offset(data: bytes, offset: int) -> int:
    """Return the byte offset right after the last sentence end strictly before `offset`, or 0."""
    source = data.decode("utf-8")
    masked = strip_comments_and_strings(source)
    limit = len(data[:offset].decode("utf-8"))
    last_end = 0
    for match in SENTENCE_END.finditer(masked):
        if match.end() <= limit:
            last_end = match.end()
        else:
            break
    return len(source[:last_end].encode("utf-8"))


def format_lsp_timeout(target: Path, data: bytes, offset: int | None, message: str) -> str:
    if offset is None:
        return message
    at = proof.location(data, offset)
    last, _ = timeout_context(data, offset)
    lines = [f"{target}:{at}: {message}"]
    if last:
        lines.append(f"last completed: {last}")
    else:
        lines[0] += " (before the first completed sentence)"
    if command := format_timeout_command(data, offset):
        lines.append(f"command: {command}")
    return "\n".join(lines)


@contextmanager
def locked_session_dir(cache: Path) -> Iterator[Path]:
    """Create a `.session-*` directory locked with flock for its entire visible lifetime."""
    staging = Path(tempfile.mkdtemp(dir=cache, prefix=".staging-"))
    fd: int | None = None
    tree = staging
    try:
        fd = os.open(staging, os.O_RDONLY | os.O_DIRECTORY)
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        for _ in range(32):
            candidate = cache / f"{proof.SESSION_DIR_PREFIX}{secrets.token_hex(6)}"
            if candidate.exists():
                continue
            try:
                os.rename(staging, candidate)
            except OSError as exc:
                if exc.errno in (errno.EEXIST, errno.ENOTEMPTY):
                    continue
                raise
            tree = candidate
            break
        else:
            raise ProofError(f"failed to publish session directory in {cache}")
        yield tree
    finally:
        shutil.rmtree(tree, ignore_errors=True)
        if fd is not None:
            os.close(fd)


class Session:
    """Keep the server and its isolated object tree alive for one active file."""

    def __init__(self, root: Path):
        self.root = root
        self.cache = proof.cache_dir()
        self.settings = settings()
        self.resources = ExitStack()
        self.document: Document | None = None
        self.identity = None

    def close(self) -> None:
        self.resources.close()
        self.document = self.identity = None

    def inspect(self, request: dict) -> dict:
        if request["settings"] != self.settings:
            raise ProofError("Rocq executable or environment changed, restart the session")
        target = proof.project_path(Path(request["file"]))
        maps = [(flag, folder, logical) for flag, folder, logical in request["maps"]]
        external_maps = [(flag, folder, logical) for flag, folder, logical in request["external_maps"]]
        coq_args = list(request["coq_args"])
        args = argparse.Namespace(
            root=self.root,
            maps=maps,
            external_maps=external_maps,
            coq_args=coq_args,
            timeout=request["timeout"],
            jobs=request["jobs"],
        )
        # Resolve once from an isolated source snapshot. Include transitive
        # inputs, load paths, compiler args, and external objects in the
        # identity, excluding the edited document.
        with ExitStack() as staging:
            tree = staging.enter_context(locked_session_dir(self.cache))
            staged = proof.stage(self.root, tree, maps)
            if target not in staged:
                raise ProofError("source outside the load paths in _CoqProject")
            data = (tree / target).read_bytes()
            at = request["at"]
            offset = None if at is None else probe_offset(data, at)
            project = proof.Project(tree, self.cache, args)
            # As in probe, terminate a trailing proof bullet for rocq dep only.
            (tree / target).write_bytes(data + b"\nShow.\n")
            graph = project.dependencies([target])
            (tree / target).write_bytes(data)
            keys = project.cache_keys(graph)
            identity = (
                target,
                maps,
                external_maps,
                coq_args,
                project.external_digests(target),
                {p: key for p, key in keys.items() if p != target},
            )
            if identity != self.identity:
                self.close()
                project.build_graph(graph, exclude={target}, keys=keys)
                coqlib = project.run("c", "-where").stdout.strip()
                self.document = staging.enter_context(
                    open_document(tree, target, maps, coqlib, args.timeout, external_maps, coq_args)
                )
                self.identity = identity
                self.resources = staging.pop_all()
            assert self.document is not None
            try:
                with deadline(args.timeout):
                    result = self.document.inspect(data, offset)
            except RocqTimeout as error:
                raise RocqTimeout(
                    format_lsp_timeout(target, data, self.document.progress_offset(data), str(error))
                ) from error
            issue = first_error(result)
            # rocq-lsp accepts a prefix being edited. A successful check
            # requires the final proof and any open scopes to have been closed.
            result["pending_proof"] = None
            result["more_errors"] = []
            result["omitted_errors"] = 0
            result["admitted"] = 0
            if offset is None and not issue and self.document.eof.get("goals") is not None:
                offset = len(data)
                result["goals"] = self.document.eof.get("goals")
                if request["action"] == "check":
                    result["pending_proof"] = {
                        "at": proof.location(data, len(data)),
                        "name": pending_proof_name(data),
                    }
            elif offset is None and (issue or request["action"] == "probe"):
                offset = proof.byte_offset(data, issue["start"]) if issue else len(data)
                with deadline(args.timeout):
                    state = self.document.eof if offset == len(data) else self.document.goals(data, offset)
                    result["goals"] = state.get("goals")
            if offset is not None:
                result["at"] = proof.location(data, offset)
            if request["action"] == "check":
                if issue:
                    annotate_types(issue)
                    hyps = lsp_hypotheses(result["goals"])
                    annotate_context_hints(issue, hyps)
                    # Re-scan current sources even if the active document did not change.
                    name = source_hints(issue, data, tree, staged, maps, target=target, hypotheses=hyps)
                    if name:
                        err_off = proof.byte_offset(data, issue["start"])
                        point = sentence_prefix_offset(data, err_off)
                        about_timeout = (
                            min(args.timeout, ABOUT_TIMEOUT)
                            if args.timeout is not None
                            else ABOUT_TIMEOUT
                        )
                        try:
                            with deadline(about_timeout):
                                info = self.document.about(data, point, name)
                            showing_goals = bool(result["goals"] and result["goals"]["goals"])
                            if info and should_attach_signature(name, info, showing_goals=showing_goals):
                                issue["signature"] = compact_signature(info)
                        except (RocqTimeout, OSError) as error:
                            self.close()
                            result["signature_error"] = str(error)
                        except ProofError as error:
                            if self.document.server.poll() is not None or self.document.items is None:
                                self.close()
                            result["signature_error"] = str(error)
                    more, omitted = subsequent_errors(data, result["diagnostics"])
                    result["more_errors"] = more
                    result["omitted_errors"] = omitted
                elif result["pending_proof"] is None:
                    if open_scopes := unclosed_scopes(data.decode("utf-8")):
                        scope_kind, scope_name = open_scopes[-1]
                        eof = proof.location(data, len(data))
                        result["diagnostics"].append({
                            "severity": "error",
                            "start": eof,
                            "end": eof,
                            "message": f"The {scope_kind} {scope_name} needs to be closed.",
                        })
                        result["at"] = eof
                        result["goals"] = None
                    else:
                        result["admitted"] = count_admitted(data)
        result["file"] = str(target)
        return result


def same_user(connection: socket.socket) -> bool:
    creds = connection.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, struct.calcsize("iII"))
    return struct.unpack("iII", creds)[1] == os.geteuid()


def send(connection: socket.socket, data: dict) -> None:
    connection.sendall(json.dumps(data, ensure_ascii=False).encode() + b"\n")


def read(connection: socket.socket) -> dict:
    with connection.makefile("rb") as stream:
        raw = stream.readline()
    if not raw:
        raise ProofError("connection to rocq-proof session closed unexpectedly")
    return json.loads(raw)


def serve(root: Path, listener: socket.socket) -> None:
    def terminate(signum, frame):
        raise SystemExit

    signal.signal(signal.SIGTERM, terminate)
    session = Session(root)
    listener.settimeout(IDLE_TIMEOUT)
    try:
        while True:
            try:
                client, _ = listener.accept()
            except TimeoutError:
                return
            with client:
                if not same_user(client):
                    continue
                client.settimeout(10)
                try:
                    request = read(client)
                    action = request["action"]
                    if action == "stop":
                        session.close()
                        listener.close()
                        send(client, {"stopped": True})
                        return
                    result = session.inspect(request)
                except (OSError, ProofError, ValueError) as error:
                    session.close()
                    result = {"error": str(error)}
                except Exception as error:
                    send(client, {"error": f"session failed: {type(error).__name__}: {error}"})
                    raise
                try:
                    send(client, result)
                except (ConnectionError, TimeoutError):
                    continue
    finally:
        session.close()


def transact(root: Path, request: dict) -> dict:
    # A Linux abstract socket has no stale pathname or caller-owned scratch
    # directory. Check peer credentials in both directions before sending data.
    if not sys.platform.startswith("linux"):
        raise ProofError("rocq-proof sessions require Linux Unix socket credentials")
    key = hashlib.sha256(os.fsencode(root)).hexdigest()
    address = f"\0rocq-proof-{os.geteuid()}-{key}"
    with socket.socket(socket.AF_UNIX) as client:
        timeout = request.get("timeout", proof.DEFAULT_TIMEOUT)
        client.settimeout(None if timeout is None else 5 * max(proof.DEFAULT_TIMEOUT, timeout))
        try:
            client.connect(address)
        except ConnectionRefusedError:
            if request["action"] == "stop":
                return {"stopped": False}
            with socket.socket(socket.AF_UNIX) as listener:
                listener.bind(address)
                listener.listen()
                fd = listener.fileno()
                subprocess.Popen([sys.executable, str(Path(__file__).resolve()), str(root), str(fd)],
                                 cwd=proof.cache_dir(), pass_fds=(fd,), start_new_session=True,
                                 stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            client.connect(address)
        if not same_user(client):
            raise ProofError("rocq-proof session belongs to another user")
        send(client, request)
        result = read(client)
    if "error" in result:
        raise ProofError(result["error"])
    return result


def _goal_hypotheses(goal: dict) -> list[str]:
    hypotheses = []
    for hyp in goal["hyps"]:
        body = f" := {' '.join(hyp['def'].split())}" if hyp["def"] is not None else ""
        hypotheses.append(f"{', '.join(hyp['names'])}{body} : {' '.join(hyp['ty'].split())}")
    return hypotheses


def lsp_hypotheses(goals: dict | None) -> list[str]:
    if not goals or not goals["goals"]:
        return []
    return _goal_hypotheses(goals["goals"][0])


def _goal_label(goal: dict) -> str:
    name = goal["info"]["name"]
    ty = " ".join(goal["ty"].split())
    if isinstance(name, list) and len(name) == 2 and name[0] == "Id":
        return f"?{name[1]} : {ty}"
    return ty


def focused_goals(goals: dict | None, selected: Sequence[int] = ()) -> str:
    if selected:
        if goals is None:
            raise ProofError("no open proof")
        focused = goals["goals"]
        total = len(focused)
        for index in selected:
            if index > total:
                raise ProofError(f"goal {index} out of range (only {total} focused goal(s))")
        items = [
            (index, _goal_hypotheses(focused[index - 1]), " ".join(focused[index - 1]["ty"].split()))
            for index in selected
        ]
        return render_selected_goals(total, items)
    if goals is None:
        return "no open proof"
    focused = goals["goals"]
    stack = [_goal_label(g) for before, after in goals["stack"] for g in (*reversed(before), *after)]
    shelf = [_goal_label(g) for g in goals["shelf"]]
    given_up = [_goal_label(g) for g in goals["given_up"]]
    return render_goals(lsp_hypotheses(goals), [" ".join(goal["ty"].split()) for goal in focused],
                        shelf=shelf, stack=stack, given_up=given_up)


def run(args: argparse.Namespace) -> None:
    if args.mode == "stop":
        result = transact(args.root, {"action": "stop"})
        print("session stopped" if result["stopped"] else "no running session")
        return
    result = transact(args.root, {
        "action": args.mode,
        "file": str(args.file),
        "maps": args.maps,
        "external_maps": args.external_maps,
        "coq_args": args.coq_args,
        "timeout": args.timeout,
        "jobs": args.jobs,
        "settings": settings(),
        "at": args.at,
    })
    if args.mode == "probe":
        print(f"{args.file}:{result['at']}: {focused_goals(result['goals'], args.goals)}")
        return
    if pending := result["pending_proof"]:
        try:
            print(format_pending_proof(str(args.file), pending["at"], pending["name"]), file=sys.stderr)
            print(focused_goals(result["goals"]), file=sys.stderr)
        except BrokenPipeError:
            raise SystemExit(1) from None
        raise SystemExit(1)
    if issue := first_error(result):
        hyps = lsp_hypotheses(result["goals"])
        message = compact_diagnostic_universes(dedup_environment(issue["message"], hyps))
        try:
            print(
                f"{args.file}:{issue['start']}: error: {bounded(message)}",
                file=sys.stderr,
            )
            for hint in diagnostic_hints(issue):
                print(bounded(hint), file=sys.stderr)
            if "signature_error" in result:
                print("signature unavailable:", bounded(result["signature_error"]), file=sys.stderr)
            print(focused_goals(result["goals"]), file=sys.stderr)
            if more := result["more_errors"]:
                print("additional errors:", file=sys.stderr)
                for extra in more:
                    print(f"  {args.file}:{extra['start']}: {concise_error(extra['message'])}", file=sys.stderr)
                if omitted := result["omitted_errors"]:
                    print(f"  … {omitted} more error(s)", file=sys.stderr)
        except BrokenPipeError:
            raise SystemExit(1) from None
        raise SystemExit(1)
    for issue in result["diagnostics"][:5]:
        print(
            f"{args.file}:{issue['start']}: {issue['severity']}: "
            f"{bounded(compact_diagnostic_universes(issue['message']))}"
        )
    print(f"checked {args.file} (rocq-lsp)")
    if note := admitted_note(result["admitted"]):
        print(note)


if __name__ == "__main__":
    with socket.socket(fileno=int(sys.argv[2])) as listener:
        serve(Path(sys.argv[1]), listener)
