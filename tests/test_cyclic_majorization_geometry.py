"""Exact zero-float pytest suite for Exact Cyclic Sum, Majorization, and
Lorentzian-Cone Deficit Geometry.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    for target in (
        ROOT.joinpath("scripts", "verify_zero_float.py"),
        ROOT.joinpath("tests", "test_cyclic_majorization_geometry.py"),
    ):
        res = vzf.audit_zero_float_ast(target)
        assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
        assert res["violations"] == 0


def test_shapiro_positive_and_refutations_exact() -> None:
    res = vzf.verify_section2_shapiro_cyclic_sums()
    assert res["n14_strictly_positive_refuted"] is True
    assert res["n25_strictly_positive_odd_refuted"] is True

    # Exhaustive integer grid for Nesbitt (n=3) and Mordell (n=4)
    for a, b, c in itertools.product(range(1, 6), repeat=3):
        lhs = 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        rhs = 3 * (a + b) * (b + c) * (c + a)
        assert lhs >= rhs
        assert (lhs == rhs) == (a == b == c)

    # Exact Troesch (1985) nonnegative n=14 witness also refutes S_14 >= 7
    x14_0 = [0, 42, 2, 42, 4, 41, 5, 39, 4, 38, 2, 38, 0, 40]
    n14, d14 = vzf.exact_shapiro_cleared(x14_0)
    assert n14 < 7 * d14

    # Exact Daykin (1971) nonnegative n=25 witness also refutes S_25 >= 25/2
    x25_0 = [0, 85, 0, 101, 0, 120, 14, 129, 41, 116, 59, 93, 64, 71, 63, 52, 60, 36, 58, 23, 58, 12, 62, 3, 71]
    n25, d25 = vzf.exact_shapiro_cleared(x25_0)
    assert 2 * n25 < 25 * d25


def test_karamata_muirhead_birkhoff_exact() -> None:
    res = vzf.verify_section3_karamata_muirhead_birkhoff()
    assert res["muirhead_deg3_deg4_lattices_exact"] is True

    # Concrete doubly stochastic integer matrix (W = 10) L2 contraction check
    P = [[5, 3, 2], [2, 5, 3], [3, 2, 5]]
    xs = [1, 4, 11]
    W = 10
    assert all(sum(row) == W for row in P)
    assert all(sum(P[i][j] for i in range(3)) == W for j in range(3))
    Px = [sum(P[i][j] * xs[j] for j in range(3)) for i in range(3)]
    gap = W**2 * sum(v**2 for v in xs) - sum(v**2 for v in Px)
    sos = sum(P[i][j] * P[i][k] * (xs[j] - xs[k]) ** 2 for i in range(3) for j in range(3) for k in range(j + 1, 3))
    assert gap == sos > 0


def test_aczel_bellman_popoviciu_lorentz_exact() -> None:
    res = vzf.verify_section4_aczel_bellman_popoviciu_lorentz()
    assert res["lorentz_boost_invariance_exact"] is True
    assert res["popoviciu_lorentzian_holder_cubic_exact"] is True

    # Concrete timelike Lorentz vectors a = (10; 3, 4, 5), b = (12; 2, 5, 6)
    a0, avec = 10, [3, 4, 5]
    b0, bvec = 12, [2, 5, 6]
    Qa = a0**2 - sum(v**2 for v in avec)
    Qb = b0**2 - sum(v**2 for v in bvec)
    Bab = a0 * b0 - sum(avec[i] * bvec[i] for i in range(3))
    assert Qa > 0 and Qb > 0 and Bab > 0
    assert Bab**2 > Qa * Qb


def test_rado_popoviciu_incremental_towers_exact() -> None:
    res = vzf.verify_section5_rado_popoviciu_towers()
    assert res["rado_n3_n4_exact"] is True
    assert res["popoviciu_n3_n4_exact"] is True


def test_vasc_schur4_motzkin_exact() -> None:
    res = vzf.verify_section6_vasc_schur4_motzkin_choilam()
    assert res["vasc_3sq_and_heptagon_exact"] is True
    assert res["motzkin_hilbert17_3sq_exact"] is True
    assert res["choi_lam_degree18_sos_exact"] is True

    # Exhaustive signed grid x, y in {-3..3} verifying Motzkin M(x,y) >= 0 and Schur4/Choi-Lam >= 0 over negative reals
    for x, y in itertools.product(range(-3, 4), repeat=2):
        M = x**4 * y**2 + x**2 * y**4 - 3 * x**2 * y**2 + 1
        assert M >= 0
        assert (M == 0) == (x in (-1, 1) and y in (-1, 1))
    for x, y, z in itertools.product(range(-2, 3), repeat=3):
        S4 = x**2 * (x - y) * (x - z) + y**2 * (y - z) * (y - x) + z**2 * (z - x) * (z - y)
        assert S4 >= 0
        assert x**4 * y**2 + y**4 * z**2 + z**4 * x**2 >= 3 * x**2 * y**2 * z**2
