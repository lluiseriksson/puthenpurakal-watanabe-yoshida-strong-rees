#!/usr/bin/env python3
"""Compile Lean 4 Init-only proofs with -DwarningAsError=true and audit axioms."""

from __future__ import annotations

import os
import re
import subprocess
import sys

LEAN_DIR = os.path.dirname(os.path.abspath(__file__))
ALLOWED_AXIOMS = {"propext", "Quot.sound"}
EXPECTED_THEOREMS = [
    "StrongRees.srp_powers_strict_mono",
    "StrongRees.sufficient_criterion_star",
    "StrongRees.pullback_srp_iff",
    "StrongRees.veronese_plucker_syzygy_S1",
    "StrongRees.veronese_lifting_identity",
    "StrongRees.veronese_telescoping_sum",
    "StrongRees.mixed_char_hankel_minor_vanishes",
    "StrongRees.anisotropic_ternary_sum_squares",
    "StrongRees.hilbert_associativity_collapse",
]


def main() -> int:
    # 1. Check no forbidden tokens (sorry, admit, native_decide, axiom, unsafe, implemented_by)
    src = open(os.path.join(LEAN_DIR, "StrongRees.lean"), "r", encoding="utf-8").read()
    for tok in ("sorry", "admit", "native_decide", "unsafe", "implemented_by"):
        assert re.search(rf"\b{tok}\b", src) is None, f"Forbidden token {tok} found!"

    # 2. Build library with lake build
    res = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        print("lake build FAILED:\n", res.stdout, res.stderr)
        return 1

    # 3. Run lake env lean AuditAxioms.lean and parse axioms
    res2 = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "AuditAxioms.lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    if res2.returncode != 0:
        print("AuditAxioms FAILED:\n", res2.stdout, res2.stderr)
        return 1

    out = res2.stdout + "\n" + res2.stderr
    print(out.strip())

    found = {}
    for line in out.splitlines():
        m_none = re.match(r"^'(\S+)' does not depend on any axioms$", line.strip())
        if m_none:
            found[m_none.group(1)] = set()
            continue
        m_ax = re.match(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m_ax:
            axs = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
            found[m_ax.group(1)] = axs

    for thm in EXPECTED_THEOREMS:
        assert thm in found, f"Missing theorem in axiom audit: {thm}"
        extra = found[thm] - ALLOWED_AXIOMS
        assert not extra, f"Forbidden axioms in {thm}: {extra}"

    print(f"LEAN_AUDIT_PASS ({len(EXPECTED_THEOREMS)} theorems, all axioms <= {{propext, Quot.sound}})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
