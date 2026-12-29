"""A synchronous, single-document client for rocq-lsp."""

import json
import os
import signal
import subprocess
from collections.abc import Sequence
from contextlib import contextmanager
from pathlib import Path
from typing import BinaryIO

from rocq_diagnostics import ProofError, RocqTimeout, byte_offset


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
    with (tree / "server.log").open("w+b") as log, subprocess.Popen(
        command, cwd=tree, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log
    ) as server:
        try:
            with deadline(timeout):
                doc = Document(server, tree, target, log)
            yield doc
        finally:
            server.terminate()
            try:
                server.wait(timeout=2)
            except subprocess.TimeoutExpired:
                server.kill()


def _messages_text(messages: Sequence) -> str:
    parts = [item["text"] if isinstance(item, dict) else item for item in messages]
    return "\n".join(part for part in parts if part).strip()


class Document:
    def __init__(self, server: subprocess.Popen, tree: Path, target: Path, log: BinaryIO):
        self.server = server
        self.log = log
        self.path = tree / target
        self.uri = self.path.as_uri()
        self.version = self.request_id = 0
        self.source = None
        self.items = None
        self.progress: dict | None = None
        self.eof: dict = {}
        self.request("initialize", {
            "processId": os.getpid(), "rootUri": tree.as_uri(), "capabilities": {},
            "initializationOptions": {
                "eager_diagnostics": False, "send_perf_data": False, "goal_after_tactic": False,
            },
        })
        self.send("initialized", {})

    def send(self, method: str, params: dict, **extra) -> None:
        raw = json.dumps({"jsonrpc": "2.0", "method": method, "params": params, **extra},
                         ensure_ascii=False).encode()
        stream = self.server.stdin
        assert stream is not None
        stream.write(f"Content-Length: {len(raw)}\r\n\r\n".encode() + raw)
        stream.flush()

    def receive(self) -> dict:
        stream = self.server.stdout
        assert stream is not None
        length = None
        while (header := stream.readline()) != b"\r\n":
            if not header:
                self.items = None
                self.log.seek(max(0, self.log.tell() - 1024))
                reason = self.log.read().decode(errors="replace").strip()
                raise ProofError(f"rocq-lsp disconnected: {reason or 'no response'}")
            name, _, value = header.partition(b":")
            if name.lower() == b"content-length":
                length = int(value)
        if length is None or length < 0:
            self.items = None
            raise ProofError("missing or invalid rocq-lsp Content-Length")
        return json.loads(stream.read(length))

    @property
    def identifier(self) -> dict:
        return {"uri": self.uri, "version": self.version}

    def request(self, method: str, params: dict) -> dict:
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
