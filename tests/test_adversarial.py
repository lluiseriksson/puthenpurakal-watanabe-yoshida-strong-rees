"""
Adversarial and regression test suite (pytest -W error) for:
  "Resolution of the Puthenpurakal, Watanabe, and Yoshida Conjecture
   on the Strong Rees Property"
"""

from __future__ import annotations

import os
import sys
import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_strict():
    counts = vzf.check_ast_zero_float(os.path.join(REPO_ROOT, "verify", "verify_zero_float.py"))
    assert counts == (0, 0, 0)


def test_adversarial_syzygy_perturbation_breaks_lifting():
    """Negative control for Theorem 1.4: violating (S1*) breaks solvability over Q, F_2, F_3."""
    r, N = 3, 2
    deg_u = r * N
    deg_h = r * (N + 1)
    pairs = [(0, 1), (0, 2), (1, 2)]
    n_h = len(pairs) * (deg_h + 1)
    n_u = (r + 1) * (deg_u + 1)

    D_rows = [[0] * n_u for _ in range(n_h)]
    for pr_id, (i, j) in enumerate(pairs):
        base_r = pr_id * (deg_h + 1)
        for k_u in range(deg_u + 1):
            D_rows[base_r + k_u + i][(j + 1) * (deg_u + 1) + k_u] -= 1
            D_rows[base_r + k_u + (j + 1)][i * (deg_u + 1) + k_u] -= 1
            D_rows[base_r + k_u + (i + 1)][j * (deg_u + 1) + k_u] += 1
            D_rows[base_r + k_u + j][(i + 1) * (deg_u + 1) + k_u] += 1

    bad_vec = [0] * n_h
    bad_vec[9] = 1
    for dom in (sp.QQ, sp.GF(2), sp.GF(3)):
        M_D = sp.Matrix(D_rows).to_DM(dom)
        M_aug = sp.Matrix([D_rows[idx] + [bad_vec[idx]] for idx in range(n_h)]).to_DM(dom)
        assert M_aug.rank() == M_D.rank() + 1


def test_adversarial_monomial_domains_cm_and_non_cm_fail_star():
    """Negative controls: both non-CM domains and CM non-MED domains violate mu((x)+m^2) <= mu(m)."""
    res_noncm = vzf.analyze_monomial_subring(
        "k[[s^2,s^3,st,t]]", [(2, 0), (3, 0), (1, 1), (0, 1)],
        "non-CM", {"u": [2, 0], "v": [0, 1], "h": [1, 0]}, 16, 12,
    )
    assert res_noncm["cm_label"] == "non-CM" and res_noncm["witness"]["mu_K"] == 5

    res_cm_free = vzf.analyze_monomial_subring(
        "k[[s^2,st,t^2,s^3]]", [(2, 0), (1, 1), (0, 2), (3, 0)],
        "CM-free", {"u": [2, 0], "v": [0, 2], "basis": [[0, 0], [1, 1], [3, 0], [4, 1]]}, 16, 12,
    )
    assert res_cm_free["cm_label"] == "CM" and res_cm_free["witness"]["mu_K"] == 6

    res_cm_hyp = vzf.analyze_monomial_subring(
        "k[[s^3,s^2t,t^3]]", [(3, 0), (2, 1), (0, 3)],
        "CM-hypersurface", {}, 18, 18,
    )
    assert res_cm_hyp["cm_label"] == "CM" and res_cm_hyp["witness"]["mu_K"] == 4


def test_adversarial_isotropic_conic_over_finite_field():
    """Negative control for Family II: x^2+y^2+z^2=0 is isotropic over F_p but anisotropic over Z/Q."""
    for p in (3, 5, 7, 11, 13):
        assert any(
            (a * a + b * b + c * c) % p == 0
            for a in range(p) for b in range(p) for c in range(p)
            if (a, b, c) != (0, 0, 0)
        )
    for a in range(-5, 6):
        for b in range(-5, 6):
            for c in range(-5, 6):
                if (a, b, c) != (0, 0, 0):
                    assert a * a + b * b + c * c > 0


def test_adversarial_3d_regular_and_A2_fail_star():
    res = vzf.verify_3d_regular_and_A2()
    assert res["reg_3d_mu_x_plus_mN"][2] == 4
    assert res["A2_mu_m"] == 3 and res["A2_mu_x_plus_m2"] == 4


def test_positive_veronese_and_rigidity_char2():
    for r in (2, 3):
        v = vzf.verify_veronese_monomial_ideals(r, max_order=3)
        assert v["ideals_checked"] > 0 and v["max_excess"] == 0
    for r in (2, 3, 4):
        rig = vzf.verify_rigidity_case(r, 2, 2)
        assert rig["rank_D"] == rig["dim_syz"]
