"""Short-lived project sessions for incremental diagnostics and goal queries."""

import argparse
import hashlib
import json
import os
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
from contextlib import ExitStack
from pathlib import Path

import rocq_proof as proof
from rocq_diagnostics import ProofError, Report, annotate_types, bounded, diagnostic_hints, render_goals
from rocq_recovery import source_hints
from rocq_rpc import Document, deadline, open_document


IDLE_TIMEOUT = 1800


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
        maps = request["maps"]
        args = argparse.Namespace(maps=maps, timeout=request["timeout"], jobs=request["jobs"])
        # Resolve once from an isolated source snapshot. Include transitive
        # inputs and load paths in the identity, excluding the edited document.
        with ExitStack() as staging:
            tree = Path(staging.enter_context(tempfile.TemporaryDirectory(dir=self.cache, prefix=".session-")))
            staged = proof.stage(self.root, tree, maps)
            if target not in staged:
                raise ProofError("source outside the load paths in _CoqProject")
            data = (tree / target).read_bytes()
            at = request["at"]
            offset = None
            if at is not None:
                offset = len(data) if at == "end" else proof.byte_offset(data, at)
            project = proof.Project(tree, self.cache, args)
            # As in probe, terminate a trailing proof bullet for rocq dep only.
            (tree / target).write_bytes(data + b"\nShow.\n")
            graph = project.dependencies([target])
            (tree / target).write_bytes(data)
            keys = project.cache_keys(graph)
            identity = (target, maps, {p: key for p, key in keys.items() if p != target})
            reused = identity == self.identity
            if not reused:
                self.close()
                project.build_graph(graph, exclude={target}, keys=keys)
                coqlib = project.run("c", "-where").stdout.strip()
                self.document = staging.enter_context(open_document(tree, target, maps, coqlib, args.timeout))
                self.identity = identity
                self.resources = staging.pop_all()
            assert self.document is not None
            with deadline(args.timeout):
                result = self.document.inspect(data, offset)
            # rocq-lsp accepts a prefix being edited. A successful check
            # requires the final proof to have been closed as well.
            if offset is None and not first_error(result) and self.document.eof.get("goals") is not None:
                result["diagnostics"].append(dict(severity="error", start=proof.location(data, len(data)),
                                                  message="unfinished proof at end of file"))
            issue = first_error(result)
            if offset is None and (issue or request["action"] == "probe"):
                offset = proof.byte_offset(data, issue["start"]) if issue else len(data)
                with deadline(args.timeout):
                    result["goals"] = self.document.goals(data, offset).get("goals")
            if offset is not None:
                result["at"] = proof.location(data, offset)
            if issue and request["action"] == "check":
                annotate_types(issue)
                # Re-scan current sources even if the active document did not change.
                name = source_hints(issue, data, tree, staged, maps)
                if name:
                    # Resolve a non-local or ambiguous application in its precise
                    # prefix, using the session's already compiled dependencies.
                    try:
                        if reused:
                            project.build_graph(graph, exclude={target}, keys=keys)
                        failure = project.compile(target)
                        point = proof.failure_offset(data, failure, Report("check", str(target)))
                        (tree / target).write_bytes(data[:point])
                        info, = project.query_each(target, [f"About {name}."])
                        if info != proof.marker_text(name):
                            issue["signature"] = info
                    except ProofError as error:
                        result["signature_error"] = str(error)
                    finally:
                        (tree / target).write_bytes(data)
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
                        send(client, {"running": False})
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
                return {"running": False}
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


def focused_goals(goals: dict | None) -> str:
    if goals is None:
        return "no open proof"
    focused = goals["goals"]
    hypotheses = []
    if focused:
        for hyp in focused[0]["hyps"]:
            body = f" := {hyp['def']}" if hyp["def"] is not None else ""
            hypotheses.append(f"{', '.join(hyp['names'])}{body} : {hyp['ty']}")
    return render_goals(hypotheses, [goal["ty"] for goal in focused])


def run(args: argparse.Namespace) -> None:
    if args.mode == "stop":
        transact(args.root, {"action": "stop"})
        print("session stopped")
        return
    result = transact(args.root, {"action": args.mode, "file": str(args.file), "maps": args.maps,
                                  "timeout": args.timeout, "jobs": args.jobs,
                                  "settings": settings(), "at": args.at})
    if args.mode == "probe":
        print(f"{args.file}:{result['at']}: {focused_goals(result['goals'])}")
        return
    if issue := first_error(result):
        print(f"{args.file}:{issue['start']}: error: {bounded(issue['message'])}", file=sys.stderr)
        for hint in diagnostic_hints(issue):
            print(bounded(hint), file=sys.stderr)
        if "signature_error" in result:
            print("signature unavailable:", bounded(result["signature_error"]), file=sys.stderr)
        print(focused_goals(result["goals"]), file=sys.stderr)
        raise SystemExit(1)
    for issue in result["diagnostics"][:5]:
        print(f"{args.file}:{issue['start']}: {issue['severity']}: {bounded(issue['message'])}")
    print(f"checked {args.file} (rocq-lsp)")


if __name__ == "__main__":
    with socket.socket(fileno=int(sys.argv[2])) as listener:
        serve(Path(sys.argv[1]), listener)
