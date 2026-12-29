"""A synchronous, single-document client for rocq-lsp."""

import ctypes
import json
import os
import select
import signal
import socket
import subprocess
import sys
import time
from collections.abc import Sequence
from contextlib import contextmanager
from pathlib import Path
from typing import BinaryIO

from rocq_diagnostics import ProofError, RocqTimeout, byte_offset


OOM_SCORE_ADJ_TARGET = 500
WATCHDOG_TICK = 0.25
_PR_SET_PDEATHSIG = 1
_LIBC = ctypes.CDLL(None, use_errno=True) if sys.platform.startswith("linux") else None
_CLIENT_DEAD_MASK = (
    select.POLLHUP
    | select.POLLERR
    | select.POLLNVAL
    | getattr(select, "POLLRDHUP", 0)
)
_CLIENT_POLL_EVENTS = select.POLLIN | _CLIENT_DEAD_MASK


class ClientDisconnected(ProofError):
    """Raised when the caller socket closes while waiting for rocq-lsp."""


def raise_oom_score_adj(
    target: int = OOM_SCORE_ADJ_TARGET,
    path: str | os.PathLike[str] = "/proc/self/oom_score_adj",
) -> bool:
    """Raise Linux oom_score_adj toward `target` so the OOM killer targets rocq-lsp first."""
    try:
        with open(path, encoding="ascii") as stream:
            current = int(stream.read().strip())
        if current >= target:
            return False
        with open(path, "w", encoding="ascii") as stream:
            stream.write(str(target))
        return True
    except OSError:
        return False


def meminfo_mb(path: str | os.PathLike[str] = "/proc/meminfo") -> tuple[int, int] | None:
    """Return `(MemTotal_MiB, MemAvailable_MiB)` from Linux `/proc/meminfo`, or None."""
    total_kb: int | None = None
    avail_kb: int | None = None
    try:
        with open(path, encoding="ascii") as stream:
            for line in stream:
                if line.startswith("MemTotal:"):
                    total_kb = int(line.split()[1])
                elif line.startswith("MemAvailable:"):
                    avail_kb = int(line.split()[1])
                if total_kb is not None and avail_kb is not None:
                    return total_kb // 1024, avail_kb // 1024
    except OSError:
        return None
    return None


def process_rss_kb(pid: int, proc_root: str | os.PathLike[str] = "/proc") -> int | None:
    """Return `VmRSS` in KiB from `/proc/<pid>/status`, or None if unavailable."""
    try:
        with open(Path(proc_root) / str(pid) / "status", encoding="ascii", errors="replace") as stream:
            for line in stream:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1])
    except OSError:
        return None
    return None


def lsp_max_mem_mb() -> int:
    """Return the per-process RSS ceiling for rocq-lsp in MiB."""
    raw = os.getenv("ROCQ_PROOF_LSP_MAX_MEM_MB")
    if raw is not None:
        try:
            value = int(raw)
        except ValueError as error:
            raise ProofError("invalid ROCQ_PROOF_LSP_MAX_MEM_MB") from error
        if value <= 0:
            raise ProofError("invalid ROCQ_PROOF_LSP_MAX_MEM_MB")
        return value
    mem = meminfo_mb()
    if mem is None:
        return 2048
    return max(512, min(4096, mem[0] // 4))


def _make_preexec(parent_pid: int):
    def _preexec() -> None:
        if _LIBC is not None:
            _LIBC.prctl(
                ctypes.c_int(_PR_SET_PDEATHSIG),
                ctypes.c_ulong(signal.SIGKILL),
                ctypes.c_ulong(0),
                ctypes.c_ulong(0),
                ctypes.c_ulong(0),
            )
            if os.getppid() != parent_pid:
                os._exit(1)
        raise_oom_score_adj()

    return _preexec


def _terminate_process_group(server: subprocess.Popen, *, immediate: bool = False) -> None:
    if server.returncode is not None:
        return
    if immediate:
        try:
            os.killpg(server.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        server.wait()
        return
    try:
        os.killpg(server.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        server.wait(timeout=2)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(server.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        server.wait()


def position(data: bytes, offset: int) -> dict:
    start = data.rfind(b"\n", 0, offset) + 1
    units = len(data[start:offset].decode().encode("utf-16-le")) // 2
    return {"line": data.count(b"\n", 0, offset), "character": units}


def lsp_location(lines: list[bytes], point: dict) -> str:
    line = point["line"]
    units = lines[line].decode().encode("utf-16-le")
    column = len(units[:2 * point["character"]].decode("utf-16-le").encode())
    return f"{line + 1}:{column}"


def diagnostics(data: bytes, items: list) -> list:
    lines = data.split(b"\n")
    severity = {1: "error", 2: "warning", 3: "info", 4: "hint"}
    return [{"severity": severity[item["severity"]], "message": item["message"],
             "start": lsp_location(lines, item["range"]["start"]),
             "end": lsp_location(lines, item["range"]["end"])}
            for item in items]


@contextmanager
def deadline(seconds: float | None):
    # The session is serial. Bound the entire exchange, including a blocked
    # write or a server that keeps sending progress without answering.
    if seconds is None:
        yield
        return

    def expired(signum, frame):
        raise RocqTimeout(f"rocq-lsp timeout after {seconds:g}s")

    previous = signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


def _format_coqproject_arg(arg: str) -> str:
    escaped = arg.replace("\\", "\\\\").replace('"', '\\"')
    return f'-arg "{escaped}"'


@contextmanager
def open_document(
    tree: Path,
    target: Path,
    maps: Sequence[tuple[str, str, str]],
    coqlib: str,
    timeout: float | None,
    external_maps: Sequence[tuple[str, str, str]] = (),
    coq_args: Sequence[str] = (),
    *,
    max_mem_mb: int | None = None,
    client: socket.socket | None = None,
):
    command = ["rocq-lsp", "--coqlib", coqlib]
    # rocq compile implicitly searches cwd for unqualified imports.
    if not any(Path(folder) == Path(".") for _, folder, _ in maps):
        # -Q ., traverses mapped subdirectories and can overwrite -R entries.
        # Give the implicit top-level objects their own flat search path.
        top = tree / ".top"
        top.mkdir()
        for obj in tree.glob("*.vo"):
            (top / obj.name).symlink_to(obj)
        command.extend(["-Q", f"{top.name},"])
    for flag, folder, logical in (*maps, *external_maps):
        command.extend([flag, f"{folder},{logical}"])
    if coq_args:
        lines = [_format_coqproject_arg(arg) for arg in coq_args]
        (tree / "_CoqProject").write_text("\n".join(lines) + "\n", encoding="utf-8")
    parent_pid = os.getpid()
    with (tree / "server.log").open("w+b") as log, subprocess.Popen(
        command,
        cwd=tree,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=log,
        bufsize=0,
        start_new_session=True,
        preexec_fn=_make_preexec(parent_pid),
    ) as server:
        try:
            with deadline(timeout):
                doc = Document(server, tree, target, log, max_mem_mb=max_mem_mb, client=client)
            yield doc
        finally:
            _terminate_process_group(server)


def _messages_text(messages: Sequence) -> str:
    parts = [item["text"] if isinstance(item, dict) else item for item in messages]
    return "\n".join(part for part in parts if part).strip()


class Document:
    max_mem_mb: int = 0
    client: socket.socket | None = None

    def __init__(
        self,
        server: subprocess.Popen,
        tree: Path,
        target: Path,
        log: BinaryIO,
        *,
        max_mem_mb: int | None = None,
        client: socket.socket | None = None,
    ):
        self.server = server
        self.log = log
        self.path = tree / target
        self.uri = self.path.as_uri()
        self.version = self.request_id = 0
        self.source = None
        self.items = None
        self.progress: dict | None = None
        self.eof: dict = {}
        self._buf = bytearray()
        self.max_mem_mb: int = lsp_max_mem_mb() if max_mem_mb is None else max_mem_mb
        self.client: socket.socket | None = client
        self._last_rss_check = 0.0
        self.request("initialize", {
            "processId": os.getpid(), "rootUri": tree.as_uri(), "capabilities": {},
            "initializationOptions": {
                "eager_diagnostics": False,
                "send_perf_data": False,
                "goal_after_tactic": False,
                "gc_quick_stats": False,
            },
        })
        self.send("initialized", {})

    def send(self, method: str, params: dict, **extra) -> None:
        raw = json.dumps({"jsonrpc": "2.0", "method": method, "params": params, **extra},
                         ensure_ascii=False).encode()
        stream = self.server.stdin
        assert stream is not None
        payload = f"Content-Length: {len(raw)}\r\n\r\n".encode() + raw
        view = memoryview(payload)
        while view:
            written = stream.write(view)
            assert written is not None
            view = view[written:]
        stream.flush()

    def _check_rss(self) -> None:
        if self.max_mem_mb <= 0:
            return
        rss_kb = process_rss_kb(self.server.pid)
        if rss_kb is not None and rss_kb > self.max_mem_mb * 1024:
            self.items = None
            _terminate_process_group(self.server, immediate=True)
            raise ProofError(
                f"rocq-lsp memory limit exceeded (RSS {rss_kb / 1024:.1f} MiB > {self.max_mem_mb} MiB)"
            )

    def _check_client_event(self, mask: int) -> bool:
        if mask & _CLIENT_DEAD_MASK:
            return True
        if mask & select.POLLIN:
            assert self.client is not None
            try:
                peek = self.client.recv(1, socket.MSG_PEEK | socket.MSG_DONTWAIT)
            except BlockingIOError:
                return False
            except OSError:
                return True
            return peek == b""
        return False

    def _client_is_closed(self) -> bool:
        if self.client is None:
            return False
        poller = select.poll()
        poller.register(self.client.fileno(), _CLIENT_POLL_EVENTS)
        return any(self._check_client_event(mask) for _, mask in poller.poll(0))

    def _abort_client_disconnect(self) -> None:
        self.items = None
        _terminate_process_group(self.server, immediate=True)
        raise ClientDisconnected("client disconnected")

    def _fill_buffer(self) -> bool:
        stream = self.server.stdout
        assert stream is not None
        stdout_fd = stream.fileno()
        poller = select.poll()
        poller.register(stdout_fd, select.POLLIN)
        client_fd = self.client.fileno() if self.client is not None else None
        if client_fd is not None:
            poller.register(client_fd, _CLIENT_POLL_EVENTS)
        timeout_ms = max(1, int(WATCHDOG_TICK * 1000))
        while True:
            now = time.monotonic()
            if now - self._last_rss_check >= WATCHDOG_TICK:
                self._last_rss_check = now
                self._check_rss()
            events = poller.poll(timeout_ms)
            if client_fd is not None:
                for fd, mask in events:
                    if fd == client_fd and self._check_client_event(mask):
                        self._abort_client_disconnect()
            for fd, mask in events:
                if fd == stdout_fd:
                    chunk = os.read(stdout_fd, 65536)
                    if not chunk:
                        return False
                    self._buf.extend(chunk)
                    return True

    def _disconnect_error(self) -> ProofError:
        self.items = None
        self.log.seek(max(0, self.log.tell() - 1024))
        reason = self.log.read().decode(errors="replace").strip()
        return ProofError(f"rocq-lsp disconnected: {reason or 'no response'}")

    def receive(self) -> dict:
        while (sep := self._buf.find(b"\r\n\r\n")) == -1:
            if not self._fill_buffer():
                raise self._disconnect_error()
        header_block = bytes(self._buf[:sep])
        del self._buf[:sep + 4]
        length = None
        for line in header_block.split(b"\r\n"):
            name, _, value = line.partition(b":")
            if name.lower() == b"content-length":
                length = int(value)
        if length is None or length < 0:
            self.items = None
            raise ProofError("missing or invalid rocq-lsp Content-Length")
        while len(self._buf) < length:
            if not self._fill_buffer():
                raise self._disconnect_error()
        body = bytes(self._buf[:length])
        del self._buf[:length]
        return json.loads(body)

    @property
    def identifier(self) -> dict:
        return {"uri": self.uri, "version": self.version}

    def request(self, method: str, params: dict) -> dict:
        self._last_rss_check = 0.0
        self._check_rss()
        if self._client_is_closed():
            self._abort_client_disconnect()
        self.request_id += 1
        self.send(method, params, id=self.request_id)
        result = None
        # With eager diagnostics disabled the final publication and the EOF
        # response can arrive in either order (notably for an empty document).
        while result is None or (self.version and self.items is None):
            msg = self.receive()
            if msg.get("method") == "textDocument/publishDiagnostics":
                publication = msg["params"]
                if publication["uri"] == self.uri and publication.get("version") == self.version:
                    self.items = publication["diagnostics"]
            elif msg.get("method") == "$/coq/fileProgress":
                progress = msg["params"]
                if self.version and progress.get("textDocument") == self.identifier:
                    if items := progress.get("processing"):
                        self.progress = items[0]["range"]["start"]
            elif "id" in msg:
                if msg["id"] != self.request_id or not isinstance(msg.get("result"), dict):
                    self.items = None
                    raise ProofError(f"rocq-lsp {method}: {msg.get('error', 'unexpected response')}")
                result = msg["result"]
                if self.version and result["textDocument"] != self.identifier:
                    self.items = None
                    raise ProofError("rocq-lsp answered for a different document or version")
        return result

    def goals(self, data: bytes, offset: int) -> dict:
        return self.request("proof/goals", {
            "textDocument": self.identifier, "position": position(data, offset),
        })

    def progress_offset(self, data: bytes) -> int | None:
        if self.progress is None:
            return None
        return byte_offset(data, lsp_location(data.split(b"\n"), self.progress))

    def _change(self, data: bytes) -> None:
        self.items = None
        self.progress = None
        self.eof = {}
        self.version += 1
        self.source = data
        self.send("textDocument/didChange", {
            "textDocument": self.identifier, "contentChanges": [{"text": data.decode()}],
        })

    def inspect(self, data: bytes, offset: int | None) -> dict:
        if self.server.poll() is not None:
            raise ProofError(f"rocq-lsp exited with status {self.server.returncode}")
        if data != self.source:
            if self.version == 0:
                self.items = None
                self.progress = None
                self.eof = {}
                self.version = 1
                self.source = data
                self.send("textDocument/didOpen", {
                    "textDocument": {**self.identifier, "languageId": "rocq", "text": data.decode()},
                })
            else:
                self.path.write_bytes(data)
                self._change(data)
            self.eof = self.goals(data, len(data))
            self.progress = None
        elif not self.eof:
            self.path.write_bytes(data)
            self.eof = self.goals(data, len(data))
        result: dict = {"version": self.version, "lsp_pid": self.server.pid}
        if offset is not None:
            state = self.eof if offset == len(data) else self.goals(data, offset)
            result["goals"] = state.get("goals")
        assert self.items is not None
        result["diagnostics"] = diagnostics(data, self.items)
        return result

    def about(self, data: bytes, point: int, name: str) -> str:
        """Query `About <name>.` incrementally at `point` without rewriting `self.path`."""
        assert self.version > 0
        assert 0 <= point <= len(data)
        if self.server.poll() is not None:
            raise ProofError(f"rocq-lsp exited with status {self.server.returncode}")
        prefix = data[:point]
        sep = b"\n" if prefix and not prefix.endswith(b"\n") else b""
        probe = prefix + sep + f"About {name}.\n".encode()
        # rocq-lsp reads didChange in memory, so self.path on disk stays at data.
        # Keep self.source equal to probe so the next inspect() sends didChange
        # and reuses the shared prefix data[:point].
        self._change(probe)
        state = self.goals(probe, len(probe) - 2)
        self.progress = None
        if err := state.get("error"):
            raise ProofError(f"rocq-lsp About {name}: {err}")
        return _messages_text(state.get("messages") or ())
