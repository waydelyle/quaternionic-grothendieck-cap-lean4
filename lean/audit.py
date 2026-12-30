"""Regenerate the Lean audit and verify the transcript against local declarations."""

from pathlib import Path
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) (\S+)")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)")
FORBIDDEN = re.compile(
    r"sorry|admit|native_decide|\+native|\baxiom\s|set_option|[\u2013\u2014]"
    r"|\b(?:Models|ProjectionLaw)\b"
)


def names(sources):
    for src in sources:
        namespace = []
        for number, line in enumerate(src.read_text().splitlines(), 1):
            if FORBIDDEN.search(line):
                raise ValueError(f"Source scan failed at {src}:{number}")
            if line.startswith("namespace "):
                namespace.append(line.split()[1])
            if line.startswith("end "):
                namespace.pop()
            match = DECL.match(line)
            if match:
                yield ".".join(namespace + [match[1]])
            elif re.search(r"\b(?:lemma|theorem)\s", line):
                raise ValueError(f"Check declaration syntax at {src}:{number}")


def verify():
    sources = sorted(Path("Grothendieck").rglob("*.lean")) + [Path("Grothendieck.lean")]
    declarations = list(names(sources))
    if not declarations or len(set(declarations)) != len(declarations):
        raise ValueError("Empty declaration list or duplicate names")
    audit = "import Grothendieck\n\n" + "".join(f"#print axioms {n}\n" for n in declarations)
    if sys.argv[1:] == ["--generate"]:
        Path("Audit.lean").write_text(audit)
        return
    if sys.argv[1:] or Path("Audit.lean").read_text() != audit:
        raise ValueError("Expected no arguments and an up-to-date Audit.lean")
    lines = Path("axioms.txt").read_text().splitlines()
    if len(lines) != len(declarations):
        raise ValueError(f"Expected {len(declarations)} reports and received {len(lines)}")
    for line, name in zip(lines, declarations):
        match = REPORT.fullmatch(line)
        if not match or match[1] != name:
            raise ValueError(f"Expected {name}, received {line}")
        if match[2] and not set(match[2].split(", ")) <= STANDARD:
            raise ValueError(f"Unexpected dependency in {line}")
    print(f"Checked {len(declarations)} theorem declarations against their Lean reports.")
    print("All dependencies are in the standard three-axiom allowlist.")


if __name__ == "__main__":
    verify()
