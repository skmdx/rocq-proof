"""Read the kernel trust summary and marked Print Assumptions responses."""

import re
from collections.abc import Iterable
from dataclasses import dataclass, field

from rocq_diagnostics import ProofError, marker_text, qualified_names


CONTEXT_FIELDS = {
    "Axioms": "axioms",
    "Constants/Inductives relying on type-in-type": "type_in_type",
    "Constants/Inductives relying on unsafe (co)fixpoints": "unsafe_fixpoints",
    "Inductives whose positivity is assumed": "assumed_positivity",
}
SAFE_THEORY = ["Rewrite rules are not allowed", "Set is predicative"]


def parse_kernel_context(log: str) -> dict[str, list[str]]:
    context: dict[str, list[str]] = {"theory": []}
    for section in re.split(r"(?m)^\* ", log)[1:]:
        label, _, value = section.strip().partition(":")
        value = value.strip()
        if label == "Theory":
            context["theory"].append(value)
            continue
        key = CONTEXT_FIELDS.get(label)
        if not key or key in context or not value:
            raise ProofError(f"unexpected rocq check context: {section.strip()}")
        context[key] = [] if value == "<none>" else value.split()
    for label, key in CONTEXT_FIELDS.items():
        if key not in context:
            raise ProofError(f"missing rocq check context: {label}")
    return context


def require_safe_context(context: dict[str, list[str]], allowed: list[str]) -> None:
    errors = []
    disallowed_axioms = False
    if sorted(context["theory"]) != SAFE_THEORY:
        errors.append("expected " + " and ".join(SAFE_THEORY) +
                      ", got " + (", ".join(context["theory"]) or "<missing>"))
    for label, key in CONTEXT_FIELDS.items():
        names = context[key]
        if key == "axioms":
            names = [name for name in names if name not in allowed]
            disallowed_axioms = bool(names)
        if names:
            errors.append(f"{label}: {', '.join(names)}")
    if errors:
        if disallowed_axioms:
            errors.append(
                "hint: pass --allow-kernel-axiom NAME ... for unused dependency axioms, "
                "or --allow-axiom NAME ... if verified declarations depend on them"
            )
        raise ProofError("rocq check rejected unsafe context\n" + "\n".join(errors))


def parse_assumptions(response: str) -> list[str] | None:
    if response == "Closed under the global context":
        return []
    if not response.startswith("Axioms:\n"):
        return None
    # Types may wrap onto indented lines. Unsafe assumptions have no 'name :'
    # header and must fail even when the constant itself was allowlisted.
    entries = [line for line in response.splitlines()[1:] if line and not line[0].isspace()]
    names = []
    for entry in entries:
        name, sep, _ = entry.partition(" :")
        if not sep:
            return None
        names.append(name)
    return names or None


def assumptions_allowed(response: str, allowed: set[str]) -> bool:
    names = parse_assumptions(response)
    return names is not None and all(name in allowed for name in names)


def normalize_search_name(name: str, lib: str) -> str:
    """Normalize a Rocq Search result name inside `lib` to `<lib>.<subpath>`."""
    parts = lib.split(".")
    for i in range(len(parts)):
        prefix = ".".join(parts[i:]) + "."
        if name.startswith(prefix):
            return f"{lib}.{name[len(prefix):]}"
    return f"{lib}.{name}"


def parse_search_names(section: str, lib: str) -> list[str]:
    """Extract normalized fully qualified declaration names from `Search _ inside <lib>.`."""
    names: list[str] = []
    for block in re.split(r"\n(?=\S)", section.strip()):
        if not block or block.startswith(('(use "About"', "Warning:", "File ")):
            continue
        raw_name, colon, _ = block.partition(":")
        if not colon:
            continue
        raw_name = raw_name.strip()
        if not raw_name or any(ch.isspace() for ch in raw_name):
            continue
        full = normalize_search_name(raw_name, lib)
        qualified_names([full], "declaration")
        names.append(full)
    return list(dict.fromkeys(names))


SYN_EQUAL_RE = re.compile(
    r"(?m)^(?:Constant|Inductive|Constructor) (\S+) \(syntactically equal to ([^\s)]+)\)"
)


@dataclass(frozen=True)
class ModuleDeclarationQueries:
    marker: str
    modules: tuple[str, ...]

    def commands(self) -> str:
        qualified_names(list(self.modules), "module")
        lines = [
            f"Require {' '.join(self.modules)}.",
            "Set Printing Width 100000.",
            'Remove Search Blacklist "Private_" "_subproof" "_subterm".',
            f"About {self.marker}.",
        ]
        for lib in self.modules:
            lines.extend([f"About {self.marker}Next.", f"Search _ inside {lib}."])
        return "\n".join(lines) + "\n"

    def parse(self, log: str) -> dict[str, list[str]]:
        _, sep, after = log.partition(marker_text(self.marker))
        _, *sections = after.split(marker_text(self.marker + "Next"))
        if not sep or len(sections) != len(self.modules):
            raise ProofError("unexpected Search response count for " + ", ".join(self.modules))
        return {
            lib: parse_search_names(section, lib)
            for lib, section in zip(self.modules, sections, strict=True)
        }


@dataclass(frozen=True)
class DeclarationAliasQueries:
    marker: str
    modules: tuple[str, ...]
    names: tuple[str, ...]

    def commands(self) -> str:
        qualified_names(list(self.modules), "module")
        qualified_names(list(self.names), "declaration")
        lines = [
            f"Require {' '.join(self.modules)}.",
            "Set Printing Width 100000.",
            f"About {self.marker}.",
            *(f"Locate {name}." for name in dict.fromkeys(self.names)),
        ]
        return "\n".join(lines) + "\n"

    def parse(self, log: str) -> dict[str, str]:
        _, sep, after = log.partition(marker_text(self.marker))
        if not sep:
            raise ProofError("unexpected Locate response for " + ", ".join(self.modules))
        return {user: canon for user, canon in SYN_EQUAL_RE.findall(after)}


def filter_canonical_declarations(
    searched: Iterable[str],
    source_names: Iterable[str],
    lib: str,
    aliases: dict[str, str],
) -> list[str]:
    """Exclude external module aliases and deduplicate declarations by canonical name."""
    prefix = f"{lib}."
    resolved: list[str] = []
    for name in searched:
        canon = aliases.get(name)
        if canon is None:
            resolved.append(name)
        elif canon.startswith(prefix):
            resolved.append(canon)
    resolved.extend(source_names)
    return list(dict.fromkeys(resolved))


@dataclass
class AssumptionQueries:
    marker: str
    names: list[str]
    allowed: list[str]
    modules: tuple[str, ...] = ()
    import_modules: bool = True
    used_axioms: list[str] = field(default_factory=list, init=False)

    def commands(self, *, locate: Iterable[str] = ()) -> str:
        qualified_names(self.names)
        lines = []
        if self.modules:
            qualified_names(list(self.modules), "module")
            req = "Require Import" if self.import_modules else "Require"
            lines.append(f"{req} {' '.join(self.modules)}.")
            lines.append("Set Printing Width 100000.")
        lines.append(f"About {self.marker}.")
        # Locate relates kernel names to the spelling used after imports. It
        # also exposes same-named constants shadowed by later target modules.
        lines.extend(f"Locate {name}." for name in dict.fromkeys([*self.allowed, *locate]))
        for name in self.names:
            lines.extend([f"About {self.marker}Next.", f"Print Assumptions {name}."])
        return "\n".join(lines) + "\n"

    def parse(self, log: str, *, failed: bool = False) -> tuple[str, list[str]]:
        before, sep, checks = log.partition(marker_text(self.marker))
        locations, *responses = checks.split(marker_text(self.marker + "Next"))
        if failed and not responses:
            raise ProofError(log.strip() or "assumption query compilation failed")
        if not sep or len(responses) > len(self.names) or (not failed and len(responses) != len(self.names)):
            raise ProofError("unexpected Print Assumptions response count for " + ", ".join(self.names))
        error = responses.pop() if failed else None

        spellings = set(self.allowed)
        canonical: dict[str, str] = {name: name for name in self.allowed}
        candidates: dict[str, set[str]] = {}
        for full, short in re.findall(
            r"(?m)^Constant (\S+)(?:\s+\(shorter name to refer to it in current context is\s+(\S+)\))?$",
            locations,
        ):
            if full in self.allowed and short:
                spellings.add(short)
                canonical[short] = full
            module, _, name = full.rpartition(".")
            if module in self.modules:
                candidates.setdefault(name, set()).add(full)

        used: set[str] = set()
        failures = []
        for name, response in zip(self.names, responses):
            matches = candidates.get(name, set())
            if len(matches) > 1:
                failures.append(f"ambiguous {name}: {', '.join(sorted(matches))}")
            else:
                axioms = parse_assumptions(response.strip())
                if axioms is None or any(ax not in spellings for ax in axioms):
                    failures.append(f"{name}: {response.strip()}")
                else:
                    used.update(canonical.get(ax, ax) for ax in axioms)
        self.used_axioms = sorted(used)
        if error is not None:
            # Compilation stops at the first unknown reference. Locate has
            # already reported other missing names in the same batch.
            name = self.names[len(responses)]
            detail = error.rpartition("Error:")[2].strip() or "assumption query compilation failed"
            failures.append(f"{name}: {detail}")
            missing = set(re.findall(r"(?m)^No object of (?:basename|suffix)\s+(\S+)$", locations))
            for name in self.names[len(responses) + 1:]:
                if name in missing:
                    failures.append(f"{name}: not found")
        return before, failures
