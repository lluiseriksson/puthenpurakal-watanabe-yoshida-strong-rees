#!/usr/bin/env python3
"""
Parse real table cells in paper/main.tex and verify exact parity against
verify/results.json (including CM/non-CM classifications in Table 1), plus
enforce prose/branding/hygiene invariants.
"""

from __future__ import annotations

import json
import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO_ROOT, "paper", "main.tex")
RES_PATH = os.path.join(REPO_ROOT, "verify", "results.json")


def strip_math_dollars(s: str) -> str:
    return s.strip().replace("$", "").strip()


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    m = re.search(
        rf"\\label\{{{re.escape(label)}\}}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.DOTALL,
    )
    assert m is not None, f"Could not find table with label {label}"
    rows = []
    for raw_line in m.group(1).splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        if line.endswith(r"\\"):
            line = line[:-2].strip()
        rows.append([c.strip() for c in line.split("&")])
    return rows


def main() -> int:
    tex = open(TEX_PATH, "r", encoding="utf-8").read()
    res = json.load(open(RES_PATH, "r", encoding="utf-8"))

    # 1. Author & branding hygiene
    assert r"\author{Lluis Eriksson}" in tex
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'\i s" not in tex

    # 2. Zero em-dash, en-dash, or double-hyphen outside \texttt{...}
    assert "\u2014" not in tex and "\u2013" not in tex
    tex_no_tt = re.sub(r"\\texttt\{[^}]*\}", "", tex)
    assert "--" not in tex_no_tt

    # 3. Zero speculative 'remains open' / hardcoded commit SHAs
    assert "remains open" not in tex.lower()
    assert re.search(r"\b[0-9a-f]{40}\b", tex) is None

    # 4. Exact Table 1 parity (tab:witnesses), INCLUDING CM/non-CM status!
    t1 = extract_table_rows(tex, "tab:witnesses")
    assert len(t1) == 8
    for idx, item in enumerate(res["monomial_witnesses"]):
        row = t1[idx]
        cm_cell = row[1].split(",")[1].strip()
        assert cm_cell == item["cm_label"], f"Tab1 row {idx} CM mismatch: {cm_cell!r} vs {item['cm_label']!r}"
        assert int(strip_math_dollars(row[2])) == item["mu_m"]
        assert int(strip_math_dollars(row[4])) == item["witness"]["mu_K"]
    assert t1[6][1].split(",")[1].strip() == "CM"
    assert int(strip_math_dollars(t1[6][2])) == 3
    assert int(strip_math_dollars(t1[6][4])) == res["reg3d_and_A2"]["reg_3d_mu_x_plus_mN"]["2"]
    assert t1[7][1].split(",")[1].strip() == "CM"
    assert int(strip_math_dollars(t1[7][2])) == res["reg3d_and_A2"]["A2_mu_m"]
    assert int(strip_math_dollars(t1[7][4])) == res["reg3d_and_A2"]["A2_mu_x_plus_m2"]

    # 5. Exact Table 2 parity (tab:rigidity)
    t2 = extract_table_rows(tex, "tab:rigidity")
    assert len(t2) == 13
    rig_map = {(x["r"], x["N"], x["char"]): x for x in res["rigidity_checks"]}
    for row in t2:
        r = int(strip_math_dollars(row[0]))
        N = int(strip_math_dollars(row[1]))
        dim_syz = int(strip_math_dollars(row[2]))
        for ch, col_idx in ((0, 3), (2, 4), (3, 5), (5, 6)):
            val = int(strip_math_dollars(row[col_idx]))
            rec = rig_map[(r, N, ch)]
            assert rec["dim_syz"] == dim_syz == val == rec["rank_D"]

    # 6. Exact Table 3 parity (tab:families)
    t3 = extract_table_rows(tex, "tab:families")
    assert len(t3) == 7
    fam1_map = {(x["m"], x["r"]): x for x in res["family_I"]["series"]}
    fam2_map = {x["r"]: x for x in res["family_II"]}

    def parse_tuple(cell: str) -> list[int]:
        return [int(v.strip()) for v in strip_math_dollars(cell).strip("()").split(",")]

    for row_idx, (m, r) in enumerate([(2, 1), (2, 2), (3, 1)]):
        rec = fam1_map[(m, r)]
        assert int(strip_math_dollars(t3[row_idx][3])) == rec["e_A"]
        assert int(strip_math_dollars(t3[row_idx][4])) == rec["mu_m"]
        assert parse_tuple(t3[row_idx][5]) == rec["H_1_to_5"]
    for row_idx, r in [(3, 1), (4, 2)]:
        rec = fam2_map[r]
        assert int(strip_math_dollars(t3[row_idx][3])) == rec["e"]
        assert int(strip_math_dollars(t3[row_idx][4])) == rec["mu_m"]
        assert parse_tuple(t3[row_idx][5]) == rec["H_0_to_5"][1:6]
    for row_idx, r in [(5, 2), (6, 3)]:
        assert int(strip_math_dollars(t3[row_idx][3])) == r
        assert int(strip_math_dollars(t3[row_idx][4])) == r + 1
        assert parse_tuple(t3[row_idx][5]) == [r * n + 1 for n in range(1, 6)]

    # 7. Exact Lean theorem names listed in Table 5 (tab:lean)
    lean_audit = open(os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean"), "r", encoding="utf-8").read()
    expected_thms = re.findall(r"#print axioms StrongRees\.(\S+)", lean_audit)
    assert len(expected_thms) == 9
    for thm in expected_thms:
        assert thm.replace("_", r"\_") in tex

    print("TEX_PARITY_ALL_PASS (Tables 1 [incl. CM status], 2, 3, 5 + author/hygiene checks verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
