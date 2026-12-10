#!/usr/bin/env python3
"""Verify that no generated or hand-written Lean file uses unsafe or cheating primitives."""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"^\s*axiom\b", re.M), "axiom"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"implemented_by"), "implemented_by"),
    (re.compile(r"\bextern\b"), "extern"),
]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def main() -> int:
    lean_files = sorted(ROOT.glob("SiLaw.lean")) + sorted((ROOT / "SiLaw").rglob("*.lean"))
    if not lean_files:
        print("No Lean files found.", file=sys.stderr)
        return 1
    failures = 0
    for path in lean_files:
        text = strip_comments(path.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN:
            if pat.search(text):
                print(f"FORBIDDEN '{label}' in {path.relative_to(ROOT)}", file=sys.stderr)
                failures += 1
    if failures:
        return 1
    print(f"OK: {len(lean_files)} Lean files checked; 0 forbidden constructs.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
