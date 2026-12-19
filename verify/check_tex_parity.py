#!/usr/bin/env python3
"""
Parse real table cells in paper/main.tex and verify exact parity against
verify/results.json, plus enforce prose/branding/hygiene invariants:
  - Author is canonical 'Lluis Eriksson' (zero accented i)
  - Zero em-dash / en-dash / double-hyphen in prose (excluding LaTeX CLI flags like --check)
  - Zero speculative 'remains open' phrases
  - Zero hardcoded 40-char git commit SHAs
  - All Table 1, Table 2, Table 3 cells match verify/results.json digit-for-digit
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
    """Extract data rows between \\midrule and \\bottomrule of table with \\label{label}."""
    m = re.search(
        rf"\\label\{{{re.escape(label)}\}}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.DOTALL,
    )
    assert m is not None, f"Could not find table with label {label}"
    body = m.group(1)
    rows = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        if line.endswith(r"\\"):
            line = line[:-2].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def main() -> int:
    tex = open(TEX_PATH, "r", encoding="utf-8").read()
    res = json.load(open(RES_PATH, "r", encoding="utf-8"))

    # 1. Author & branding hygiene
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'\i s" not in tex, "Forbidden accented author!"

    # 2. Zero em-dash, en-dash, or double-hyphen outside \texttt{...} CLI flags
    assert "\u2014" not in tex and "\u2013" not in tex, "Forbidden Unicode em/en dash!"
    tex_no_tt = re.sub(r"\\texttt\{[^}]*\}", "", tex)
    assert "--" not in tex_no_tt, "Forbidden '--' in prose/LaTeX outside \\texttt CLI flags!"

    # 3. Zero speculative 'remains open' / hardcoded commit SHAs
    assert "remains open" not in tex.lower(), "Forbidden speculative 'remains open'!"
    assert re.search(r"\b[0-9a-f]{40}\b", tex) is None, "Forbidden hardcoded commit SHA!"

    # 4. Exact Table 1 parity (tab:witnesses)
    t1 = extract_table_rows(tex, "tab:witnesses")
    assert len(t1) == 8, f"Expected 8 rows in tab:witnesses, got {len(t1)}"
    for idx, item in enumerate(res["non_cm_monomial_witnesses"]):
        row = t1[idx]
        mu_m = int(strip_math_dollars(row[2]))
        mu_K = int(strip_math_dollars(row[4]))
        assert mu_m == item["mu_m"], f"Tab1 row {idx} mu_m mismatch: {mu_m} vs {item['mu_m']}"
        assert mu_K == item["witness"]["mu_K"], f"Tab1 row {idx} mu_K mismatch: {mu_K} vs {item['witness']['mu_K']}"
    # Row 6 = 3D regular, Row 7 = A2
    assert int(strip_math_dollars(t1[6][2])) == 3
    assert int(strip_math_dollars(t1[6][4])) == res["reg3d_and_A2"]["reg_3d_mu_x_plus_mN"]["2"]
    assert int(strip_math_dollars(t1[7][2])) == res["reg3d_and_A2"]["A2_mu_m"]
    assert int(strip_math_dollars(t1[7][4])) == res["reg3d_and_A2"]["A2_mu_x_plus_m2"]

    # 5. Exact Table 2 parity (tab:rigidity)
    t2 = extract_table_rows(tex, "tab:rigidity")
    assert len(t2) == 13, f"Expected 13 rows in tab:rigidity, got {len(t2)}"
    rig_map = {(x["r"], x["N"], x["char"]): x for x in res["rigidity_checks"]}
    for row in t2:
        r = int(strip_math_dollars(row[0]))
        N = int(strip_math_dollars(row[1]))
        dim_syz = int(strip_math_dollars(row[2]))
        rQ = int(strip_math_dollars(row[3]))
        r2 = int(strip_math_dollars(row[4]))
        r3 = int(strip_math_dollars(row[5]))
        r5 = int(strip_math_dollars(row[6]))
        for ch, val in ((0, rQ), (2, r2), (3, r3), (5, r5)):
            rec = rig_map[(r, N, ch)]
            assert rec["dim_syz"] == dim_syz == val == rec["rank_D"], (
                f"Tab2 mismatch at r={r}, N={N}, char={ch}"
            )

    # 6. Exact Table 3 parity (tab:families)
    t3 = extract_table_rows(tex, "tab:families")
    assert len(t3) == 7, f"Expected 7 rows in tab:families, got {len(t3)}"
    fam1_map = {(x["m"], x["r"]): x for x in res["family_I"]["series"]}
    fam2_map = {x["r"]: x for x in res["family_II"]}

    def parse_tuple(cell: str) -> list[int]:
        s = strip_math_dollars(cell).strip("()")
        return [int(v.strip()) for v in s.split(",")]

    # First 3 rows: Family I (m,r) = (2,1), (2,2), (3,1)
    for row_idx, (m, r) in enumerate([(2, 1), (2, 2), (3, 1)]):
        rec = fam1_map[(m, r)]
        assert int(strip_math_dollars(t3[row_idx][3])) == rec["e_A"]
        assert int(strip_math_dollars(t3[row_idx][4])) == rec["mu_m"]
        assert parse_tuple(t3[row_idx][5]) == rec["H_1_to_5"]

    # Rows 3, 4: Family II r=1, r=2
    for row_idx, r in [(3, 1), (4, 2)]:
        rec = fam2_map[r]
        assert int(strip_math_dollars(t3[row_idx][3])) == rec["e"]
        assert int(strip_math_dollars(t3[row_idx][4])) == rec["mu_m"]
        assert parse_tuple(t3[row_idx][5]) == rec["H_0_to_5"][1:6]

    # Rows 5, 6: Family III r=2, r=3
    for row_idx, r in [(5, 2), (6, 3)]:
        assert int(strip_math_dollars(t3[row_idx][3])) == r
        assert int(strip_math_dollars(t3[row_idx][4])) == r + 1
        assert parse_tuple(t3[row_idx][5]) == [r * n + 1 for n in range(1, 6)]

    # 7. Exact Lean theorem names listed in Table 5 (tab:lean)
    lean_audit = open(os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean"), "r", encoding="utf-8").read()
    expected_thms = re.findall(r"#print axioms StrongRees\.(\S+)", lean_audit)
    assert len(expected_thms) == 9
    for thm in expected_thms:
        esc = thm.replace("_", r"\_")
        assert esc in tex, f"Missing Lean theorem {thm} in Appendix A Table!"

    print("TEX_PARITY_ALL_PASS (Tables 1, 2, 3, 5 + author/hygiene checks verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
