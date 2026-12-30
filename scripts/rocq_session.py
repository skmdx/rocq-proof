"""Short-lived project sessions for incremental diagnostics and goal queries."""

import argparse
import errno
import fcntl
import hashlib
import json
import math
import os
import secrets
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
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
from rocq_rpc import (
    ClientDisconnected, Document, deadline, lsp_max_mem_mb, meminfo_mb, open_document,
    process_rss_kb,
)
from rocq_source import SENTENCE_END, probe_offset, strip_comments_and_strings, unclosed_scopes


DEFAULT_MAX_SESSIONS = 2
IDLE_TIMEOUT = 300
ABOUT_TIMEOUT = 5.0
SESSION_REGISTRY_DIR = ".lsp-sessions"
SESSION_REGISTRY_LOCK = ".lsp-sessions.lock"
DEFAULT_MIN_AVAIL_MB_CAP = 2048
STOP_REQUEST_TIMEOUT = 2.0


class SessionUnavailable(Exception):
    """LSP session could not be acquired due to policy limits; caller falls back to batch."""


def max_sessions() -> int:
    raw = os.getenv("ROCQ_PROOF_MAX_SESSIONS")
    if raw is None:
        return DEFAULT_MAX_SESSIONS
    try:
        value = int(raw)
    except ValueError as error:
        raise ProofError("invalid ROCQ_PROOF_MAX_SESSIONS") from error
    if value < 0:
        raise ProofError("invalid ROCQ_PROOF_MAX_SESSIONS")
    return value


def idle_timeout() -> float:
    raw = os.getenv("ROCQ_PROOF_IDLE_TIMEOUT")
    if raw is None:
        return float(IDLE_TIMEOUT)
    try:
        value = float(raw)
    except ValueError as error:
        raise ProofError("invalid ROCQ_PROOF_IDLE_TIMEOUT") from error
    if not math.isfinite(value) or value <= 0:
        raise ProofError("invalid ROCQ_PROOF_IDLE_TIMEOUT")
    return value


def min_avail_mb(mem_total_mb: int | None) -> int:
    raw = os.getenv("ROCQ_PROOF_MIN_AVAIL_MB")
    if raw is not None:
        try:
            value = int(raw)
        except ValueError as error:
            raise ProofError("invalid ROCQ_PROOF_MIN_AVAIL_MB") from error
        if value < 0:
            raise ProofError("invalid ROCQ_PROOF_MIN_AVAIL_MB")
        return value
    if mem_total_mb is None:
        return 0
    return min(DEFAULT_MIN_AVAIL_MB_CAP, mem_total_mb // 10)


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

    def inspect(self, request: dict, *, client: socket.socket | None = None) -> dict:
        if request["settings"] != self.settings:
            raise ProofError("Rocq executable or environment changed, restart the session")
        target = proof.project_path(Path(request["file"]))
        maps = [(flag, folder, logical) for flag, folder, logical in request["maps"]]
        external_maps = [(flag, folder, logical) for flag, folder, logical in request["external_maps"]]
        coq_args = list(request["coq_args"])
        max_mem_mb = request.get("max_mem_mb")
        if max_mem_mb is None:
            max_mem_mb = lsp_max_mem_mb()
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
            target_cached = (
                {target: (keys[target], {str(dep): keys[dep] for dep in graph[target]})}
                if proof._valid_cached_vo(self.cache, keys[target])
                else {}
            )
            if identity != self.identity:
                self.close()
                project.build_graph(graph, exclude={target}, keys=keys)
                if target_cached:
                    project._record_lsp_index(target_cached)
                coqlib = project.run("c", "-where").stdout.strip()
                self.document = staging.enter_context(
                    open_document(
                        tree, target, maps, coqlib, args.timeout, external_maps, coq_args,
                        max_mem_mb=max_mem_mb, client=client,
                    )
                )
                self.identity = identity
                self.resources = staging.pop_all()
            else:
                project._record_lsp_index(target_cached)
            assert self.document is not None
            self.document.max_mem_mb = max_mem_mb
            self.document.client = client
            try:
                if (
                    request["action"] == "probe"
                    and offset is not None
                    and offset < len(data)
                    and not (self.document.source == data and self.document.eof)
                ):
                    eval_data = data[:offset]
                    eval_offset: int | None = len(eval_data)
                else:
                    eval_data = data
                    eval_offset = offset
                try:
                    with deadline(args.timeout):
                        result = self.document.inspect(eval_data, eval_offset)
                except RocqTimeout as error:
                    raise RocqTimeout(
                        format_lsp_timeout(
                            target, eval_data, self.document.progress_offset(eval_data), str(error)
                        )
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
                            except ClientDisconnected:
                                self.close()
                                raise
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
            finally:
                if self.document is not None:
                    self.document.client = None
            if self.document is not None and max_mem_mb > 0:
                rss_kb = process_rss_kb(self.document.server.pid)
                recycle_mb = max_mem_mb // 2
                if rss_kb is not None and recycle_mb > 0 and rss_kb > recycle_mb * 1024:
                    self.close()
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


def _session_key(root: Path) -> str:
    return hashlib.sha256(os.fsencode(root)).hexdigest()


def _session_address(key: str) -> str:
    return f"\0rocq-proof-{os.geteuid()}-{key}"


def _registry_dir(cache: Path) -> Path:
    directory = cache / SESSION_REGISTRY_DIR
    directory.mkdir(mode=0o700, exist_ok=True)
    return directory


def _registry_lock_path(cache: Path) -> Path:
    return cache / SESSION_REGISTRY_LOCK


@contextmanager
def _registry_lock(cache: Path) -> Iterator[None]:
    fd = os.open(_registry_lock_path(cache), os.O_RDWR | os.O_CREAT, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        os.close(fd)


def _write_meta(fd: int, record: dict, min_size: int = 0) -> int:
    raw = json.dumps(record, ensure_ascii=False).encode("utf-8") + b"\n"
    # Pad with trailing spaces so in-place updates never shrink or call ftruncate
    # while scanners read the file concurrently.
    size = max(len(raw), min_size)
    if len(raw) < size:
        raw = raw[:-1] + b" " * (size - len(raw)) + b"\n"
    os.pwrite(fd, raw, 0)
    return size


class _SessionLease:
    """Holds a daemon's lifetime exclusive flock on `.lsp-sessions/<key>.json`."""

    def __init__(self, cache: Path, root: Path, address: str, fd: int | None):
        self.cache = cache
        self.root = root
        self.address = address
        self.path = _registry_dir(cache) / f"{_session_key(root)}.json"
        if fd is None:
            fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o600)
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            os.ftruncate(fd, 0)
        else:
            os.set_inheritable(fd, False)
        self.fd: int | None = fd
        self._size = os.fstat(fd).st_size
        self.update(busy=True)

    def update(self, *, busy: bool) -> None:
        if self.fd is None:
            return
        record = {
            "pid": os.getpid(),
            "root": os.fsdecode(self.root),
            "address": self.address,
            "last_used": time.time(),
            "busy": busy,
        }
        self._size = _write_meta(self.fd, record, self._size)

    def close(self) -> None:
        if self.fd is None:
            return
        fd = self.fd
        self.fd = None
        lock_fd: int | None = None
        try:
            # Non-blocking so exiting daemons never invert lock order against
            # registry callers waiting for this flock to drop.
            lock_fd = os.open(_registry_lock_path(self.cache), os.O_RDWR | os.O_CREAT, 0o600)
            fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            my_ino = os.fstat(fd).st_ino
            try:
                if self.path.stat().st_ino == my_ino:
                    self.path.unlink()
            except FileNotFoundError:
                pass
        except OSError:
            pass
        finally:
            if lock_fd is not None:
                os.close(lock_fd)
            os.close(fd)


def _scan_live_sessions(cache: Path) -> list[dict]:
    """Return live session records and unlink unlocked stale entries. Caller holds `_registry_lock`."""
    reg_dir = _registry_dir(cache)
    live: list[dict] = []
    with os.scandir(reg_dir) as it:
        for entry in it:
            if not entry.name.endswith(".json"):
                continue
            path = Path(entry.path)
            try:
                fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
            except OSError:
                continue
            try:
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except OSError as exc:
                    if exc.errno not in (errno.EAGAIN, errno.EACCES, errno.EWOULDBLOCK):
                        continue
                    raw = os.pread(fd, 65536, 0)
                    try:
                        record = json.loads(raw)
                    except (UnicodeDecodeError, json.JSONDecodeError):
                        record = {"pid": 0, "root": "", "address": "", "last_used": 0.0, "busy": True}
                    record["_path"] = path
                    live.append(record)
                    continue
                try:
                    path.unlink()
                except FileNotFoundError:
                    pass
            finally:
                os.close(fd)
    return live


def _wait_meta_released(path: Path, timeout: float = 2.0) -> bool:
    end = time.monotonic() + timeout
    while True:
        try:
            fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        except FileNotFoundError:
            return True
        except OSError:
            return False
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError as exc:
                if exc.errno not in (errno.EAGAIN, errno.EACCES, errno.EWOULDBLOCK):
                    return False
            else:
                try:
                    if path.stat().st_ino == os.fstat(fd).st_ino:
                        path.unlink()
                except FileNotFoundError:
                    pass
                return True
        finally:
            os.close(fd)
        if time.monotonic() >= end:
            return False
        time.sleep(0.02)


def _stop_registered_session(entry: dict, timeout: float = STOP_REQUEST_TIMEOUT) -> bool:
    path: Path = entry["_path"]
    address: str = entry.get("address", "")
    stopped_via_rpc = False
    if address:
        try:
            with socket.socket(socket.AF_UNIX) as client:
                client.settimeout(timeout)
                client.connect(address)
                if same_user(client):
                    send(client, {"action": "stop"})
                    reply = read(client)
                    stopped_via_rpc = bool(reply.get("stopped"))
        except (OSError, ProofError, ValueError):
            pass
    if stopped_via_rpc:
        return _wait_meta_released(path, timeout=1.0)
    pid = entry.get("pid") or 0
    if not pid:
        try:
            pid = json.loads(path.read_bytes()).get("pid") or 0
        except (OSError, ValueError):
            pid = 0
    if pid > 0:
        try:
            os.kill(pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
    return _wait_meta_released(path, timeout=timeout)


def _acquire_meta_fd(cache: Path, root: Path, address: str, timeout: float = 3.0) -> tuple[int, Path]:
    """Acquire an exclusive flock on `<key>.json` and write initial busy metadata before spawning."""
    path = _registry_dir(cache) / f"{_session_key(root)}.json"
    end = time.monotonic() + timeout
    while True:
        fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            os.close(fd)
            if exc.errno not in (errno.EAGAIN, errno.EACCES, errno.EWOULDBLOCK):
                raise
            if time.monotonic() >= end:
                raise ProofError("timed out waiting for previous rocq-proof session to exit")
            time.sleep(0.02)
            continue
        try:
            if path.stat().st_ino != os.fstat(fd).st_ino:
                os.close(fd)
                continue
        except FileNotFoundError:
            os.close(fd)
            continue
        os.ftruncate(fd, 0)
        _write_meta(fd, {
            "pid": 0,
            "root": os.fsdecode(root),
            "address": address,
            "last_used": time.time(),
            "busy": True,
        })
        return fd, path


def stop_all_sessions() -> int:
    """Stop every live registered rocq-lsp session in the current cache."""
    if not sys.platform.startswith("linux"):
        return 0
    cache = proof.cache_path()
    if not (cache / SESSION_REGISTRY_DIR).is_dir():
        return 0
    cache = proof.cache_dir()
    stopped = 0
    with _registry_lock(cache):
        for entry in _scan_live_sessions(cache):
            if _stop_registered_session(entry):
                stopped += 1
    return stopped


def serve(root: Path, listener: socket.socket, meta_fd: int | None = None) -> None:
    def terminate(signum, frame):
        raise SystemExit

    signal.signal(signal.SIGTERM, terminate)
    os.set_inheritable(listener.fileno(), False)
    session = Session(root)
    address = _session_address(_session_key(root))
    lease = _SessionLease(session.cache, root, address, meta_fd)
    idle = idle_timeout()
    first_accept = True
    try:
        while True:
            listener.settimeout(min(2.0, idle) if first_accept else idle)
            try:
                client, _ = listener.accept()
            except TimeoutError:
                if first_accept:
                    first_accept = False
                    lease.update(busy=False)
                    if idle <= 2.0:
                        return
                    continue
                return
            first_accept = False
            with client:
                if not same_user(client):
                    lease.update(busy=False)
                    continue
                lease.update(busy=True)
                client.settimeout(10)
                try:
                    request = read(client)
                    action = request["action"]
                    if action == "stop":
                        session.close()
                        listener.close()
                        lease.close()
                        send(client, {"stopped": True})
                        return
                    result = session.inspect(request, client=client)
                except ClientDisconnected:
                    session.close()
                    lease.update(busy=False)
                    continue
                except (OSError, ProofError, ValueError) as error:
                    session.close()
                    result = {"error": str(error)}
                except Exception as error:
                    try:
                        send(client, {"error": f"session failed: {type(error).__name__}: {error}"})
                    except OSError:
                        pass
                    raise
                lease.update(busy=False)
                try:
                    send(client, result)
                except (ConnectionError, TimeoutError):
                    pass
    finally:
        session.close()
        listener.close()
        lease.close()


def _prepare_spawn(cache: Path, limit: int) -> None:
    """Enforce low-memory guard and global session cap under `_registry_lock(cache)`."""
    live = _scan_live_sessions(cache)
    mem = meminfo_mb()
    if mem is not None:
        mem_total, mem_avail = mem
        threshold = min_avail_mb(mem_total)
        if threshold > 0 and mem_avail < threshold:
            idle_entries = sorted(
                (entry for entry in live if not entry.get("busy")),
                key=lambda entry: entry.get("last_used", 0.0),
            )
            for entry in idle_entries:
                _stop_registered_session(entry)
            live = _scan_live_sessions(cache)
            mem_after = meminfo_mb()
            if mem_after is not None and mem_after[1] < threshold:
                raise SessionUnavailable(
                    f"available memory {mem_after[1]} MiB below threshold {threshold} MiB"
                )
    if len(live) >= limit:
        idle_entries = sorted(
            (entry for entry in live if not entry.get("busy")),
            key=lambda entry: entry.get("last_used", 0.0),
        )
        need = len(live) - limit + 1
        evicted = 0
        for entry in idle_entries:
            if evicted >= need:
                break
            if _stop_registered_session(entry):
                evicted += 1
        live = _scan_live_sessions(cache)
        if len(live) >= limit:
            raise SessionUnavailable(f"all {len(live)} rocq-lsp session(s) are busy (limit {limit})")


def transact(root: Path, request: dict) -> dict:
    # A Linux abstract socket has no stale pathname or caller-owned scratch
    # directory. Check peer credentials in both directions before sending data.
    if not sys.platform.startswith("linux"):
        raise ProofError("rocq-proof sessions require Linux Unix socket credentials")
    is_stop = request["action"] == "stop"
    limit = 0 if is_stop else max_sessions()
    if not is_stop and limit == 0:
        raise SessionUnavailable("rocq-lsp sessions disabled (ROCQ_PROOF_MAX_SESSIONS=0)")
    key = _session_key(root)
    address = _session_address(key)
    with socket.socket(socket.AF_UNIX) as client:
        timeout = request.get("timeout", proof.DEFAULT_TIMEOUT)
        client.settimeout(None if timeout is None else 5 * max(proof.DEFAULT_TIMEOUT, timeout))
        try:
            client.connect(address)
        except ConnectionRefusedError:
            if is_stop:
                return {"stopped": False}
            cache = proof.cache_dir()
            with _registry_lock(cache):
                try:
                    client.connect(address)
                except ConnectionRefusedError:
                    _prepare_spawn(cache, limit)
                    meta_fd, meta_path = _acquire_meta_fd(cache, root, address)
                    spawned = False
                    try:
                        with socket.socket(socket.AF_UNIX) as listener:
                            listener.bind(address)
                            listener.listen()
                            listener_fd = listener.fileno()
                            subprocess.Popen(
                                [
                                    sys.executable,
                                    str(Path(__file__).resolve()),
                                    str(root),
                                    str(listener_fd),
                                    str(meta_fd),
                                ],
                                cwd=cache,
                                pass_fds=(listener_fd, meta_fd),
                                start_new_session=True,
                                stdin=subprocess.DEVNULL,
                                stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL,
                            )
                            spawned = True
                    finally:
                        if not spawned:
                            try:
                                if meta_path.stat().st_ino == os.fstat(meta_fd).st_ino:
                                    meta_path.unlink()
                            except FileNotFoundError:
                                pass
                        os.close(meta_fd)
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


def run(args: argparse.Namespace) -> bool:
    if args.mode == "stop":
        if getattr(args, "all", False):
            stopped = stop_all_sessions()
            print(f"stopped {stopped} session(s)" if stopped else "no running session")
            return True
        result = transact(args.root, {"action": "stop"})
        print("session stopped" if result["stopped"] else "no running session")
        return True
    try:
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
            "max_mem_mb": lsp_max_mem_mb(),
        })
    except SessionUnavailable:
        return False
    if args.mode == "probe":
        print(f"{args.file}:{result['at']}: {focused_goals(result['goals'], args.goals)}")
        return True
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
    return True


if __name__ == "__main__":
    meta_fd = int(sys.argv[3]) if len(sys.argv) > 3 else None
    with socket.socket(fileno=int(sys.argv[2])) as listener:
        serve(Path(sys.argv[1]), listener, meta_fd)
