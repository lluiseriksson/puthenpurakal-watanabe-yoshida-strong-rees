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
    """Verify verify_zero_float.py contains zero floats, float calls, or float libs."""
    counts = vzf.check_ast_zero_float(os.path.join(REPO_ROOT, "verify", "verify_zero_float.py"))
    assert counts == (0, 0, 0)


def test_adversarial_syzygy_perturbation_breaks_lifting():
    """
    Negative control for Theorem 1.4:
    For r = 3, N = 2 over Q and F_2, a tuple (h_{0,1}, h_{0,2}, h_{1,2}) that
    VIOLATES the Plucker syzygy (S1*) MUST NOT lie in the image of the
    linearized minor map D_{3,2}.
    """
    r, N = 3, 2
    deg_u = r * N       # 6
    deg_h = r * (N + 1) # 9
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

    # Perturbed vector: h_{0,1} = Y^9 (coeff index 9 = 1), h_{0,2} = 0, h_{1,2} = 0.
    # Syzygy requires X^2 h_{1,2} - X Y h_{0,2} + Y^2 h_{0,1} = Y^11 != 0.
    bad_vec = [0] * n_h
    bad_vec[9] = 1

    for dom in (sp.QQ, sp.GF(2), sp.GF(3)):
        M_D = sp.Matrix(D_rows).to_DM(dom)
        aug_rows = [D_rows[idx] + [bad_vec[idx]] for idx in range(n_h)]
        M_aug = sp.Matrix(aug_rows).to_DM(dom)
        # Rank strictly increases => no solution exists!
        assert M_aug.rank() == M_D.rank() + 1


def test_adversarial_non_cm_domains_violate_srp_bound():
    """
    Negative control for Theorem 1.3(a):
    Non-CM 2D monomial domains over k = bar(k) MUST fail mu((x) + m^N) <= mu(m).
    """
    # k[[s^2, s^3, st, t]]: mu(m) = 4, mu((s^3) + m^2) = 5 > 4
    res1 = vzf.analyze_monomial_subring("k[[s^2,s^3,st,t]]", [(2, 0), (3, 0), (1, 1), (0, 1)], 16, 12)
    assert res1["mu_m"] == 4
    assert res1["witness"] is not None and res1["witness"]["mu_K"] == 5

    # Macaulay quartic k[[s^4, s^3 t, s t^3, t^4]]: mu(m) = 4, mu((t^4) + m^2) = 6 > 4
    res2 = vzf.analyze_monomial_subring("Macaulay", [(4, 0), (3, 1), (1, 3), (0, 4)], 26, 26)
    assert res2["mu_m"] == 4
    assert res2["witness"] is not None and res2["witness"]["mu_K"] == 6


def test_adversarial_isotropic_conic_over_finite_field():
    """
    Negative control for Counterexample Family II:
    Over F_p (e.g., F_5, F_7, F_11), x^2 + y^2 + z^2 = 0 ALWAYS has a nontrivial
    solution (Chevalley-Warning), so C(F_p) != empty and C ~= P^1_{F_p}!
    Over Q/R, x^2 + y^2 + z^2 = 0 has NO nontrivial solution.
    """
    for p in (3, 5, 7, 11, 13):
        found = False
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if (a, b, c) != (0, 0, 0) and (a * a + b * b + c * c) % p == 0:
                        found = True
                        break
                if found:
                    break
            if found:
                break
        assert found, f"Expected isotropic point on x^2+y^2+z^2=0 over F_{p}"

    # Over Z/Q, verify anisotropy on [-5, 5]^3 \ {(0,0,0)}
    for a in range(-5, 6):
        for b in range(-5, 6):
            for c in range(-5, 6):
                if (a, b, c) != (0, 0, 0):
                    assert a * a + b * b + c * c > 0


def test_adversarial_3d_regular_and_A2_fail_star():
    """Verify 3D regular ring and 2D A2 normal rational double point both violate (*)."""
    res = vzf.verify_3d_regular_and_A2()
    assert res["reg_3d_mu_x_plus_mN"][2] == 4
    assert res["A2_mu_m"] == 3 and res["A2_mu_x_plus_m2"] == 4


def test_positive_veronese_and_rigidity_char2():
    """Verify positive Veronese ideals (r=2,3) and char-2 rigidity lifting (r=2,3,4)."""
    for r in (2, 3):
        v = vzf.verify_veronese_monomial_ideals(r, max_order=3)
        assert v["ideals_checked"] > 0 and v["max_excess"] == 0
    for r in (2, 3, 4):
        rig = vzf.verify_rigidity_case(r, 2, 2)  # char 2!
        assert rig["rank_D"] == rig["dim_syz"]
