#!/usr/bin/env python3
"""High-precision 35-digit mpmath coordinate generator for Figure 1 of
Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry.

Emits the exact 1:1 pgfplots coordinate arrays pasted verbatim into paper/main.tex.
Strictly separated from the zero-float symbolic proof verifier.
"""
from __future__ import annotations

import mpmath as mp

mp.mp.dps = 35


def shapiro_sum(xs: list[mp.mpf]) -> mp.mpf:
    n = len(xs)
    return sum(xs[i] / (xs[(i + 1) % n] + xs[(i + 2) % n]) for i in range(n))


def vasc_norm_deficit(t: mp.mpf) -> mp.mpf:
    a = t**2 + t + 1
    b = 4 - t**2
    c = 2 - t
    denom = (a**2 + b**2 + c**2) ** 2
    p7 = t**3 + t**2 - 2 * t - 1
    num = 7 * (t**2 + 3) * p7**2
    return num / denom


def fmt_zero_clean(val: mp.mpf, digits: int = 6) -> str:
    if abs(val) < mp.mpf("1e-25"):
        return "0.0"
    return mp.nstr(val, digits)


def main() -> None:
    print("=== PANEL A: SHAPIRO REFUTATION DEFICIT S_n(x + eps) - n/2 vs SHIFT eps ===")
    x14_0 = [mp.mpf(v) for v in (0, 42, 2, 42, 4, 41, 5, 39, 4, 38, 2, 38, 0, 40)]
    x25_0 = [mp.mpf(v) for v in (0, 85, 0, 101, 0, 120, 14, 129, 41, 116, 59, 93, 64, 71, 63, 52, 60, 36, 58, 23, 58, 12, 62, 3, 71)]

    # Exact zero-crossing eps* for n=14 and n=25 (in units of 1e-2)
    eps14_zero = mp.findroot(lambda e: shapiro_sum([v + e for v in x14_0]) - mp.mpf(7), mp.mpf("0.012"))
    eps25_zero = mp.findroot(lambda e: shapiro_sum([v + e for v in x25_0]) - mp.mpf("12.5"), mp.mpf("0.35"))

    # Plot scaled deficit 10^4 * (S_14(x+eps) - 7) on eps in [0, 0.020] AND 10^3 * (S_25(x+10*eps) - 12.5)
    # Even cleaner: plot normalized relative excess 10^4 * (S_n / (n/2) - 1) vs shift fraction delta in [0, 0.004]
    # where x_i(delta) = x_i + delta * max(x)!
    m14 = max(x14_0)
    m25 = max(x25_0)
    d14_zero = eps14_zero / m14
    d25_zero = eps25_zero / m25

    deltas = [mp.mpf("0.004") * k / 20 for k in range(21)]
    d14_grid = sorted(set(deltas + [mp.mpf("0.01") / m14, d14_zero]))
    d25_grid = sorted(set(deltas + [mp.mpf("0.2") / m25, d25_zero]))

    pts14 = [
        (mp.nstr(1000 * dl, 5), fmt_zero_clean(10000 * (shapiro_sum([v + dl * m14 for v in x14_0]) / 7 - 1), 6))
        for dl in d14_grid
    ]
    pts25 = [
        (mp.nstr(1000 * dl, 5), fmt_zero_clean(10000 * (shapiro_sum([v + dl * m25 for v in x25_0]) / mp.mpf("12.5") - 1), 6))
        for dl in d25_grid
    ]
    print("% Shapiro_n14_rel_excess_1e4 (x = 1000*delta):")
    print(" ".join(f"({x},{y})" for x, y in pts14))
    print("% Shapiro_n25_rel_excess_1e4 (x = 1000*delta):")
    print(" ".join(f"({x},{y})" for x, y in pts25))

    print("\n=== PANEL B: VASC NORMALIZED QUARTIC DEFICIT ALONG HEPTAGON CURVE ===")
    r1 = 2 * mp.cos(6 * mp.pi / 7)
    r2 = 2 * mp.cos(4 * mp.pi / 7)
    r3 = 2 * mp.cos(2 * mp.pi / 7)
    base_ts = [mp.mpf("-1.95") + mp.mpf("3.45") * k / 46 for k in range(47)]
    ts = sorted(set(base_ts + [r1, r2, r3]))
    vasc_pts = [(mp.nstr(t, 6), fmt_zero_clean(vasc_norm_deficit(t), 6)) for t in ts]
    print("% Vasc_Heptagon_Norm_Deficit:")
    print(" ".join(f"({x},{y})" for x, y in vasc_pts))

    print("\n=== BENCHMARKS ===")
    print("n=14 Troesch (delta=0): S14 =", mp.nstr(shapiro_sum(x14_0), 12), "eps14_zero =", mp.nstr(eps14_zero, 10), "1000*d14_zero =", mp.nstr(1000 * d14_zero, 8))
    print("n=25 Daykin  (delta=0): S25 =", mp.nstr(shapiro_sum(x25_0), 12), "eps25_zero =", mp.nstr(eps25_zero, 10), "1000*d25_zero =", mp.nstr(1000 * d25_zero, 8))
    print("Heptagon roots: r1 =", mp.nstr(r1, 10), "r2 =", mp.nstr(r2, 10), "r3 =", mp.nstr(r3, 10))


if __name__ == "__main__":
    main()
