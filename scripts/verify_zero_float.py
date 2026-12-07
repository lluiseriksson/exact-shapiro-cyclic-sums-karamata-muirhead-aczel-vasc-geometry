#!/usr/bin/env python3
"""Zero-float symbolic verifier for Exact Cyclic Sum, Majorization, and
Lorentzian-Cone Deficit Geometry (Shapiro, Karamata, Muirhead, Aczel,
Popoviciu, Bellman, Rado, Vasc, Schur-4, Motzkin, Choi-Lam).

Every computation uses exact SymPy Integers, Rationals, and Polynomials:
zero float/complex literals, zero true-division '/' or '/=' operators,
zero negative integer powers, and zero numerical solvers, enforced by a
maximally hardened AST self-audit.
"""
from __future__ import annotations

import ast
import math
import pathlib
from typing import Any

import sympy as sp

FORBIDDEN_FLOAT_CALLS = frozenset({
    "float", "Float", "evalf", "n", "N", "nroots", "nsolve", "complex", "round", "Decimal", "sympify", "S",
})
FORBIDDEN_FLOAT_MODULES = frozenset({"cmath", "numpy", "mpmath", "decimal", "scipy", "statistics"})
FORBIDDEN_MATH_ATTRS = frozenset({
    "sqrt", "sin", "cos", "tan", "exp", "log", "log10", "pow", "fabs", "fsum", "isclose", "pi", "e", "inf", "nan",
})


def _is_neg_int_const(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and node.value < 0:
        return True
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
        and node.operand.value > 0
    ):
        return True
    return False


def audit_zero_float_ast(script_path: pathlib.Path | None = None) -> dict[str, Any]:
    """Maximally hardened AST audit: zero float/complex literals, zero '/' or '/=' operators,
    zero negative integer powers, zero floating-point math/solver calls."""
    path = pathlib.Path(__file__) if script_path is None else script_path
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: non-exact literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                    violations.append(f"line {node.lineno}: forbidden float module import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                violations.append(f"line {node.lineno}: forbidden float module import {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden true-division '/' operator")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden augmented true-division '/=' operator")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if _is_neg_int_const(node.right):
                violations.append(f"line {node.lineno}: negative exponent on int base")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "math" and node.attr in FORBIDDEN_MATH_ATTRS:
                violations.append(f"line {node.lineno}: forbidden math.{node.attr}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and fn.attr in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{fn.attr}()")
            elif isinstance(fn, ast.Name) and fn.id == "pow" and len(node.args) >= 2 and _is_neg_int_const(node.args[1]):
                violations.append(f"line {node.lineno}: pow() with negative exponent")
    assert not violations, f"Zero-float AST audit failed: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "file": path.name, "violations": 0}


def exact_shapiro_cleared(xs: list[int]) -> tuple[int, int]:
    """Return exact integer pair (num, den) for S_n(xs) = num / den with zero division operators."""
    n = len(xs)
    denoms = [xs[(i + 1) % n] + xs[(i + 2) % n] for i in range(n)]
    assert all(d > 0 for d in denoms)
    L = math.lcm(*denoms)
    num = sum(xs[i] * (L // denoms[i]) for i in range(n))
    return num, L


def verify_section2_shapiro_cyclic_sums() -> dict[str, Any]:
    """Section 2: Nesbitt (n=3), Mordell-Shapiro (n=4), Shapiro (n=5), all-N Lagrange CS,
    and strictly positive integer refutations at n=14 and n=25."""
    a, b, c, d, e = sp.symbols("a b c d e", positive=True)

    # Thm 1: Nesbitt n=3 exact 3-term SOS
    nesb_lhs = 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c)) - 3 * (a + b) * (b + c) * (c + a)
    nesb_rhs = (a + b) * (a - b) ** 2 + (b + c) * (b - c) ** 2 + (c + a) * (c - a) ** 2
    assert sp.expand(nesb_lhs - nesb_rhs) == 0

    # Thm 2: Mordell-Shapiro n=4 exact 2-square SOS
    mord_lhs = (a + b + c + d) ** 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
    assert sp.expand(mord_lhs - ((a - c) ** 2 + (b - d) ** 2)) == 0

    # Thm 3: Shapiro n=5 exact 10-square all-pairs SOS
    xs5 = (a, b, c, d, e)
    s5_lhs = 4 * sum(xs5) ** 2 - 10 * sum(xs5[i] * (xs5[(i + 1) % 5] + xs5[(i + 2) % 5]) for i in range(5))
    s5_rhs = sum((xs5[i] - xs5[j]) ** 2 for i in range(5) for j in range(i + 1, 5))
    assert sp.expand(s5_lhs - s5_rhs) == 0

    # Thm 4: All-N Lagrange-Cauchy-Schwarz identity for N = 2..6
    for N in range(2, 7):
        us = sp.symbols(f"lu1:{N + 1}", real=True)
        vs = sp.symbols(f"lv1:{N + 1}", real=True)
        lhs = sum(u**2 for u in us) * sum(v**2 for v in vs) - sum(us[i] * vs[i] for i in range(N)) ** 2
        rhs = sum((us[i] * vs[j] - us[j] * vs[i]) ** 2 for i in range(N) for j in range(i + 1, N))
        assert sp.expand(lhs - rhs) == 0

    # Thm 5: Strictly positive integer refutation at n = 14 (shifted Troesch 1985 witness)
    x14_pos = [1, 4201, 201, 4201, 401, 4101, 501, 3901, 401, 3801, 201, 3801, 1, 4001]
    assert len(x14_pos) == 14 and all(v > 0 for v in x14_pos)
    n14, d14 = exact_shapiro_cleared(x14_pos)
    assert n14 < 7 * d14  # Strictly < 14/2 = 7

    # Thm 6: Strictly positive integer refutation at n = 25 (shifted Daykin 1971 witness)
    x25_pos = [
        1, 426, 1, 506, 1, 601, 71, 646, 206, 581, 296, 466, 321,
        356, 316, 261, 301, 181, 291, 116, 291, 61, 311, 16, 356,
    ]
    assert len(x25_pos) == 25 and all(v > 0 for v in x25_pos)
    n25, d25 = exact_shapiro_cleared(x25_pos)
    assert 2 * n25 < 25 * d25  # Strictly < 25/2

    return {
        "nesbitt_mordell_shapiro_n3_n4_n5_exact": True,
        "lagrange_cs_N_range": [2, 3, 4, 5, 6],
        "n14_strictly_positive_refuted": True,
        "n25_strictly_positive_odd_refuted": True,
    }


def verify_section3_karamata_muirhead_birkhoff() -> dict[str, Any]:
    """Section 3: Karamata Abel summation, Robin Hood T-transform, Muirhead deg-3 & deg-4 lattices,
    Chebyshev rearrangement, and all-N doubly stochastic L2 contraction."""
    # Thm 7: All-N Karamata Abel-summation identity for N = 2..6
    for N in range(2, 7):
        cs = sp.symbols(f"kc1:{N + 1}", real=True)
        xs = sp.symbols(f"kx1:{N + 1}", real=True)
        ys = sp.symbols(f"ky1:{N + 1}", real=True)
        lhs = sum(cs[i] * (xs[i] - ys[i]) for i in range(N))
        rhs = cs[N - 1] * (sum(xs) - sum(ys)) + sum(
            (cs[k] - cs[k + 1]) * (sum(xs[: k + 1]) - sum(ys[: k + 1])) for k in range(N - 1)
        )
        assert sp.expand(lhs - rhs) == 0

    # Thm 8: Robin Hood T-transform quadratic & cubic convexity deficits
    u, v, x1, x2 = sp.symbols("u v x1 x2", real=True)
    W = u + v
    xp, yp = u * x1 + v * x2, v * x1 + u * x2
    assert sp.expand(W**2 * (x1**2 + x2**2) - (xp**2 + yp**2) - 2 * u * v * (x1 - x2) ** 2) == 0
    assert sp.expand(W**3 * (x1**3 + x2**3) - (xp**3 + yp**3) - 3 * u * v * W * (x1 + x2) * (x1 - x2) ** 2) == 0

    # Thms 9 & 10: Muirhead degree-3 and degree-4 partition lattices
    x, y, z = sp.symbols("x y z", real=True)
    m300 = 2 * (x**3 + y**3 + z**3)
    m210 = x**2 * y + x * y**2 + y**2 * z + y * z**2 + z**2 * x + z * x**2
    m111 = 6 * x * y * z
    assert sp.expand(m300 - m210 - ((x + y) * (x - y) ** 2 + (y + z) * (y - z) ** 2 + (z + x) * (z - x) ** 2)) == 0
    assert sp.expand(m210 - m111 - (x * (y - z) ** 2 + y * (z - x) ** 2 + z * (x - y) ** 2)) == 0

    m400 = 2 * (x**4 + y**4 + z**4)
    m310 = x**3 * y + x * y**3 + y**3 * z + y * z**3 + z**3 * x + z * x**3
    m220 = 2 * (x**2 * y**2 + y**2 * z**2 + z**2 * x**2)
    m211 = 2 * x * y * z * (x + y + z)
    assert sp.expand(
        m400 - m310 - ((x**2 + x * y + y**2) * (x - y) ** 2 + (y**2 + y * z + z**2) * (y - z) ** 2 + (z**2 + z * x + x**2) * (z - x) ** 2)
    ) == 0
    assert sp.expand(m310 - m220 - (x * y * (x - y) ** 2 + y * z * (y - z) ** 2 + z * x * (z - x) ** 2)) == 0
    assert sp.expand(m220 - m211 - (x**2 * (y - z) ** 2 + y**2 * (z - x) ** 2 + z**2 * (x - y) ** 2)) == 0

    # Thm 11: All-N Chebyshev rearrangement identity for N = 2..6
    for N in range(2, 7):
        as_ = sp.symbols(f"ca1:{N + 1}", real=True)
        bs_ = sp.symbols(f"cb1:{N + 1}", real=True)
        lhs = N * sum(as_[i] * bs_[i] for i in range(N)) - sum(as_) * sum(bs_)
        rhs = sum((as_[i] - as_[j]) * (bs_[i] - bs_[j]) for i in range(N) for j in range(i + 1, N))
        assert sp.expand(lhs - rhs) == 0

    # Thm 12: Per-row weighted Jensen identity + full symbolic N x N doubly-stochastic contraction (N = 2, 3)
    for N in range(2, 5):
        ps = sp.symbols(f"dp1:{N + 1}", real=True)
        xs = sp.symbols(f"dx1:{N + 1}", real=True)
        lhs = sum(ps) * sum(ps[j] * xs[j] ** 2 for j in range(N)) - sum(ps[j] * xs[j] for j in range(N)) ** 2
        rhs = sum(ps[j] * ps[k] * (xs[j] - xs[k]) ** 2 for j in range(N) for k in range(j + 1, N))
        assert sp.expand(lhs - rhs) == 0

    W_ds, p11, p12, p21, p22 = sp.symbols("W_ds p11 p12 p21 p22", real=True)
    ds2 = [[p11, W_ds - p11], [W_ds - p11, p11]]
    xs2 = sp.symbols("dsx1:3", real=True)
    lhs2 = W_ds**2 * sum(v**2 for v in xs2) - sum(sum(ds2[i][j] * xs2[j] for j in range(2)) ** 2 for i in range(2))
    rhs2 = sum(ds2[i][j] * ds2[i][k] * (xs2[j] - xs2[k]) ** 2 for i in range(2) for j in range(2) for k in range(j + 1, 2))
    assert sp.expand(lhs2 - rhs2) == 0

    p13 = W_ds - p11 - p12
    p23 = W_ds - p21 - p22
    ds3 = [
        [p11, p12, p13],
        [p21, p22, p23],
        [W_ds - p11 - p21, W_ds - p12 - p22, p11 + p12 + p21 + p22 - W_ds],
    ]
    xs3 = sp.symbols("dsy1:4", real=True)
    lhs3 = W_ds**2 * sum(v**2 for v in xs3) - sum(sum(ds3[i][j] * xs3[j] for j in range(3)) ** 2 for i in range(3))
    rhs3 = sum(ds3[i][j] * ds3[i][k] * (xs3[j] - xs3[k]) ** 2 for i in range(3) for j in range(3) for k in range(j + 1, 3))
    assert sp.expand(lhs3 - rhs3) == 0

    return {
        "karamata_abel_N_range": [2, 3, 4, 5, 6],
        "robin_hood_exact": True,
        "muirhead_deg3_deg4_lattices_exact": True,
        "chebyshev_and_doubly_stochastic_exact": True,
    }


def verify_section4_aczel_bellman_popoviciu_lorentz() -> dict[str, Any]:
    """Section 4: Aczel all-N Lorentzian-cone SOS, Bellman Minkowski-Lorentz triangle,
    rational Lorentz-boost invariance, and Popoviciu (p=3, q=3/2) Lorentzian-Holder SOS."""
    a0, b0 = sp.symbols("a0 b0", real=True)
    for N in range(1, 5):
        as_ = sp.symbols(f"la1:{N + 1}", real=True)
        bs_ = sp.symbols(f"lb1:{N + 1}", real=True)
        A2 = sum(v**2 for v in as_)
        B2 = sum(v**2 for v in bs_)
        AB = sum(as_[i] * bs_[i] for i in range(N))
        # Thm 13 & 14: Exact cleared Aczel SOS
        lhs = A2 * ((a0 * b0 - AB) ** 2 - (a0**2 - A2) * (b0**2 - B2))
        lag = sum((as_[i] * bs_[j] - as_[j] * bs_[i]) ** 2 for i in range(N) for j in range(i + 1, N))
        rhs = (b0 * A2 - a0 * AB) ** 2 + (a0**2 - A2) * lag
        assert sp.expand(lhs - rhs) == 0
        # Thm 15: Bellman reverse triangle decomposition
        Q_sum = (a0 + b0) ** 2 - sum((as_[i] + bs_[i]) ** 2 for i in range(N))
        assert sp.expand(Q_sum - (a0**2 - A2) - (b0**2 - B2) - 2 * (a0 * b0 - AB)) == 0

    # Thm 16: Rational Pythagorean Lorentz-boost invariance
    a1, b1, p, q = sp.symbols("a1 b1 p q", real=True)
    a0p, a1p = (p**2 + q**2) * a0 + 2 * p * q * a1, 2 * p * q * a0 + (p**2 + q**2) * a1
    b0p, b1p = (p**2 + q**2) * b0 + 2 * p * q * b1, 2 * p * q * b0 + (p**2 + q**2) * b1
    assert sp.expand((a0p**2 - a1p**2) - (p**2 - q**2) ** 2 * (a0**2 - a1**2)) == 0
    assert sp.expand((a0p * b0p - a1p * b1p) - (p**2 - q**2) ** 2 * (a0 * b0 - a1 * b1)) == 0
    assert sp.expand(
        ((a0p * b0p - a1p * b1p) ** 2 - (a0p**2 - a1p**2) * (b0p**2 - b1p**2))
        - (p**2 - q**2) ** 4 * ((a0 * b0 - a1 * b1) ** 2 - (a0**2 - a1**2) * (b0**2 - b1**2))
    ) == 0

    # Thm 17: Popoviciu (1959) Lorentzian-Holder (p=3, q=3/2) exact factorization
    y0, y1 = sp.symbols("y0 y1", real=True)
    pop_lhs = (a0 * y0**2 - a1 * y1**2) ** 3 - (a0**3 - a1**3) * (y0**3 - y1**3) ** 2
    pop_rhs = (a0 * y1 - a1 * y0) ** 2 * (
        a0 * y1 * (y0**3 - y1**3) + a1 * y0 * (y0**3 - y1**3) + y0 * y1 * (a0 * y0**2 - a1 * y1**2)
    )
    assert sp.expand(pop_lhs - pop_rhs) == 0

    return {
        "aczel_bellman_N_range": [1, 2, 3, 4],
        "lorentz_boost_invariance_exact": True,
        "popoviciu_lorentzian_holder_cubic_exact": True,
    }


def verify_section5_rado_popoviciu_towers() -> dict[str, Any]:
    """Section 5: Rado (n=3, 4) and Popoviciu (n=3, 4) incremental AM-GM tower identities."""
    x, y, z, W, T, a, b, c, S_var, d = sp.symbols("x y z W T a b c S_var d", real=True)
    # Thm 18: Rado n=3
    assert sp.expand(z**6 + 2 * x**3 * y**3 - 3 * x**2 * y**2 * z**2 - (z**2 - x * y) ** 2 * (z**2 + 2 * x * y)) == 0
    # Thm 19: Rado n=4
    assert sp.expand(W**4 + 3 * T**4 - 4 * T**3 * W - (W - T) ** 2 * (W**2 + 2 * W * T + 3 * T**2)) == 0
    # Thm 20: Popoviciu n=3
    assert sp.expand(4 * (a + b + c) ** 3 - 27 * (a + b) ** 2 * c - (a + b - 2 * c) ** 2 * (4 * a + 4 * b + c)) == 0
    # Thm 21: Popoviciu n=4
    assert sp.expand(27 * (S_var + d) ** 4 - 256 * S_var**3 * d - (S_var - 3 * d) ** 2 * (27 * S_var**2 + 14 * S_var * d + 3 * d**2)) == 0
    return {"rado_n3_n4_exact": True, "popoviciu_n3_n4_exact": True}


def verify_section6_vasc_schur4_motzkin_choilam() -> dict[str, Any]:
    """Section 6: Vasc 3-square SOS + heptagon root identity, Schur-4 global 2-square SOS,
    Motzkin Hilbert-17 3-square multiplier SOS, and Choi-Lam + all-N cyclic Laplacian cone."""
    a, b, c, t, x, y, z = sp.symbols("a b c t x y z", real=True)

    # Thm 22: Vasc quartic cyclic 3-square SOS
    vasc_lhs = 2 * ((a**2 + b**2 + c**2) ** 2 - 3 * (a**3 * b + b**3 * c + c**3 * a))
    vasc_rhs = (
        (a**2 - b**2 - a * b + 2 * b * c - c * a) ** 2
        + (b**2 - c**2 - b * c + 2 * c * a - a * b) ** 2
        + (c**2 - a**2 - c * a + 2 * a * b - b * c) ** 2
    )
    assert sp.expand(vasc_lhs - vasc_rhs) == 0

    # Thm 23: Vasc heptagon exact factorization via minimal polynomial P_7(t) = t^3 + t^2 - 2*t - 1
    aa, bb, cc = t**2 + t + 1, 4 - t**2, 2 - t
    p7 = t**3 + t**2 - 2 * t - 1
    assert sp.expand((aa**2 + bb**2 + cc**2) ** 2 - 3 * (aa**3 * bb + bb**3 * cc + cc**3 * aa) - 7 * (t**2 + 3) * p7**2) == 0
    assert sp.expand((aa**2 - bb**2 - aa * bb + 2 * bb * cc - cc * aa) - (t + 5) * p7) == 0
    assert sp.expand((bb**2 - cc**2 - bb * cc + 2 * cc * aa - aa * bb) - (2 * t - 4) * p7) == 0
    assert sp.expand((cc**2 - aa**2 - cc * aa + 2 * aa * bb - bb * cc) - (-3 * t - 1) * p7) == 0

    # Thm 24: Global real degree-4 Schur 2-square SOS
    S4 = x**2 * (x - y) * (x - z) + y**2 * (y - z) * (y - x) + z**2 * (z - x) * (z - y)
    assert sp.expand(4 * S4 - ((2 * x**2 - y**2 - z**2 - x * y - x * z + 2 * y * z) ** 2 + 3 * (y - z) ** 2 * (x - y - z) ** 2)) == 0

    # Thm 25: Motzkin Hilbert-17 3-square multiplier SOS
    M = x**4 * y**2 + x**2 * y**4 - 3 * x**2 * y**2 + 1
    assert sp.expand((x**2 + y**2) * M - (x**2 * y**2 * (x**2 + y**2 - 2) ** 2 + (x**2 * y - y) ** 2 + (x * y**2 - x) ** 2)) == 0

    # Thm 26: Ternary cubic AM-GM SOS, Choi-Lam degree-18 cubic AM-GM SOS certificate, and all-N cyclic Laplacian
    assert sp.expand(2 * (a**3 + b**3 + c**3 - 3 * a * b * c) - (a + b + c) * ((a - b) ** 2 + (b - c) ** 2 + (c - a) ** 2)) == 0
    U, V, W_cl = x**4 * y**2, y**4 * z**2, z**4 * x**2
    P_cl = x**2 * y**2 * z**2
    assert sp.expand(27 * U * V * W_cl - (3 * P_cl) ** 3) == 0
    cl_sos = (U + V + W_cl) * ((U - V) ** 2 + (V - W_cl) ** 2 + (W_cl - U) ** 2) + 6 * (
        W_cl * (U - V) ** 2 + U * (V - W_cl) ** 2 + V * (W_cl - U) ** 2
    )
    assert sp.expand(2 * ((U + V + W_cl) ** 3 - 27 * U * V * W_cl) - cl_sos) == 0
    for N in range(2, 7):
        xs = sp.symbols(f"cy1:{N + 1}", real=True)
        lhs = sum((xs[i] - xs[(i + 1) % N]) ** 2 for i in range(N))
        rhs = 2 * sum(v**2 for v in xs) - 2 * sum(xs[i] * xs[(i + 1) % N] for i in range(N))
        assert sp.expand(lhs - rhs) == 0

    return {
        "vasc_3sq_and_heptagon_exact": True,
        "schur4_global_2sq_exact": True,
        "motzkin_hilbert17_3sq_exact": True,
        "choi_lam_degree18_sos_exact": True,
        "cyclic_laplacian_N_range": [2, 3, 4, 5, 6],
    }


def main() -> None:
    results = {
        "ast_audit": audit_zero_float_ast(),
        "section2_shapiro_cyclic_sums": verify_section2_shapiro_cyclic_sums(),
        "section3_karamata_muirhead_birkhoff": verify_section3_karamata_muirhead_birkhoff(),
        "section4_aczel_bellman_popoviciu_lorentz": verify_section4_aczel_bellman_popoviciu_lorentz(),
        "section5_rado_popoviciu_towers": verify_section5_rado_popoviciu_towers(),
        "section6_vasc_schur4_motzkin_choilam": verify_section6_vasc_schur4_motzkin_choilam(),
    }
    for section, payload in results.items():
        print(f"[PASS] {section}: {payload}")
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
