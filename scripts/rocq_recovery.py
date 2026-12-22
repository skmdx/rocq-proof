"""Targeted source hints and one prefix replay for a failed compilation."""

import difflib
import heapq
import re
from pathlib import Path
from typing import TYPE_CHECKING

from rocq_diagnostics import IDENTIFIER, Compilation, ProofError, Report, byte_offset, marker_text
from rocq_source import PROOF_END, PROOF_START, VERNAC_MODS, candidates, signature_end, strip_comments_and_strings

if TYPE_CHECKING:
    from rocq_proof import Project


NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
MISSING = re.compile(
    rf"""(?:["']?({NAME})["']?\s+was not found\b|Cannot find\s+"""
    rf"""(?:(?:the\s+)?(?:reference|variable|constant|object|identifier|lemma)\s+)?["']?({NAME}))"""
)
APPLICATION = re.compile(r"Illegal application|Not enough arguments|applied to too many|Cannot infer", re.I)
HEADS = (
    rf'Cannot infer (?:the )?(?:implicit )?(?:parameter|argument)\s+\S+\s+of\s+"?@?({NAME})',
    rf'Not enough arguments (?:for|to)\s+(?:(?:the )?(?:function|constant|constructor)\s+)?"?@?({NAME})',
    rf'"?@?({NAME})"?\s+(?:is )?applied to too many',
    rf'(?:expression|term|function|constant|constructor)\s+"\(?@?({NAME})',
)


def in_proof(data: bytes, result: Compilation, offset: int) -> bool:
    """Look backwards over completed Rocq sentences, including proofs omitting Proof."""
    for span in reversed(result.spans):
        if span.end > offset:
            continue
        sentence = strip_comments_and_strings(data[span.start:span.end].decode()).strip()
        sentence = re.sub(rf"^(?:(?:Time|Timeout\s+\d+)\s+)*{VERNAC_MODS}", "", sentence)
        if PROOF_END.match(sentence):
            return False
        if PROOF_START.match(sentence) or re.match(r"(?:Goal|(?:Next )?Obligation)\b", sentence):
            return True
        if re.match(r"Proof\b", sentence):  # Proof <term>. closes immediately.
            return False
        if re.match(r"(?:Theorem|Lemma|Fact|Remark|Corollary|Proposition|Property|Example|"
                    r"Definition|Fixpoint|CoFixpoint|Instance)\b", sentence):
            return signature_end(sentence) == len(sentence)
    return False


def describe(item: dict) -> str:
    return f"{item['name']} ({item['file']}:{item['line']}): {item['statement']}"


def suggestions(name: str, items) -> list[str]:
    query = name.split(".")[-1].casefold()
    matcher = difflib.SequenceMatcher(b=query)

    def ranked():
        for item in items:
            label = item["name"].split(".")[-1].casefold()
            if label == query:
                yield 0, 0, describe(item)
            elif query in label or (len(label) >= 3 and label in query):
                yield 1, abs(len(label) - len(query)), describe(item)
            else:
                matcher.set_seq1(label)
                if matcher.quick_ratio() >= 0.65 and (score := matcher.ratio()) >= 0.65:
                    yield 2, -score, describe(item)

    return [text for _, _, text in heapq.nsmallest(5, ranked())]


def source_hints(diagnostic: dict, data: bytes, tree: Path, staged: list[Path], maps: list) -> str | None:
    """Return an applied name only when its signature still needs About."""
    message = diagnostic["message"].rpartition("Error:")[2]
    if missing := MISSING.search(message):
        name = missing[1] or missing[2]
        hits = suggestions(name, candidates(tree, staged, maps, public=True))
        if hits:
            diagnostic["suggestions"] = hits
        return None
    if APPLICATION.search(message):
        # The pretty-printer may hide the head behind notation (e.g. S 0 is 1).
        for pattern in HEADS:
            if match := re.search(pattern, message, re.I):
                name = match[1]
                break
        else:
            if "start" not in diagnostic:
                return None
            start = byte_offset(data, diagnostic["start"])
            match = re.match(rf"[\s(@]*({NAME})", data[start:].decode())
            if not match:
                return None
            name = match[1]
    elif "type_diff" in diagnostic and "start" in diagnostic:
        # For a mistyped argument Rocq points at the argument, omitting
        # the head of the application from the error message.
        point = byte_offset(data, diagnostic["start"])
        prefix = strip_comments_and_strings(data[:point].decode())
        match = re.search(rf"(?:\(|:=)\s*@?({NAME})\s+[^().]*$", prefix)
        if not match:
            return None
        name = match[1]
    else:
        return None
    pattern = re.compile("^" + re.escape(name.split(".")[-1]) + "$")
    hits = [item for item in candidates(tree, staged, maps, pattern)
            if item["name"].endswith("." + name) or item["name"] == name]
    if len(hits) == 1:
        diagnostic["signature"] = describe(hits[0])
        return None
    # Let Rocq resolve ambiguous short names in the actual import context.
    return name


def explain(project: "Project", target: Path, staged: list[Path], data: bytes, offset: int,
            result: Compilation, output: Report) -> None:
    diagnostic = output.diagnostics[-1]
    try:
        about = source_hints(diagnostic, data, project.tree, staged, project.args.maps)
        goals = in_proof(data, result, offset)
        if not goals and not about:
            return
        commands = [f"About {about}."] if about else []
        if goals:
            commands.extend(["Show Conjectures.", "Show."])
        (project.tree / target).write_bytes(data[:offset])
        with output.phase("explain"):
            answers = project.query_each(target, commands)
        if about:
            info = answers.pop(0)
            if info != marker_text(about):
                diagnostic["signature"] = info
        if goals:
            output.proof, output.goals = answers
    except (OSError, ProofError, UnicodeError) as error:
        output.explanation_error = str(error)
