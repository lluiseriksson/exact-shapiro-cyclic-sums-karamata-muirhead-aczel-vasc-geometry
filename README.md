# Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Scope:** Standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, `0 sorry`, core axioms only, 26/26 distinct source-matched axiom audit) + maximally hardened zero-float AST-audited SymPy & `pytest` (`ZERO_FLOAT_AST_CLEAN`, zero `/` or `/=` operators) + 35-digit `mpmath` visualization pipeline.

## Overview

This repository establishes a unified, division-free algebraic-deficit architecture across five foundational pillars of cyclic inequalities, majorization, Lorentzian cones, incremental AM–GM towers, and real positive-semidefinite polynomial cones, with all 26 constituent theorems machine-checked over $\mathbb{Z}$ in standalone zero-Mathlib Lean 4.36.0 (whose polynomial identities and explicit SOS/positive-factor decompositions hold identically over $\mathbb{R}$):

1. **Shapiro Cyclic Sums ($n=3, 4, 5$) & Strictly-Positive Integer Refutations at $n=14, 25$ (Theorems 1–6):**
   - Exact cleared 3-term SOS for Nesbitt's inequality ($n=3$) with equilateral biconditional (`nesbitt_n3_exact_sos`).
   - Exact 2-square SOS for Mordell–Shapiro ($n=4$) and 10-square all-pairs SOS for Shapiro ($n=5$), paired with universal all-$N$ Lagrange–Cauchy–Schwarz SOS (`mordell_shapiro_n4_cauchy_schwarz_sos`, `shapiro_n5_all_pairs_sos`, `all_N_weighted_cauchy_schwarz_lagrange`).
   - Machine-checked **strictly positive** integer counterexample refutations of Shapiro's conjecture at BOTH sharp thresholds: even $n=14$ (shifted Troesch 1985 witness, $S_{14} < 7$) and odd $n=25$ (shifted Daykin 1971 witness, $S_{25} < 25/2$) via exact division-free cross-multiplied integer arithmetic (`shapiro_n14_strictly_positive_refutation`, `shapiro_n25_strictly_positive_odd_refutation`).

2. **Karamata–Muirhead Majorization, Chebyshev Rearrangement & All-$N$ Doubly-Stochastic Contraction (Theorems 7–12):**
   - Universal all-$N$ Karamata Abel-summation majorization identity (`all_N_karamata_abel_summation_majorization`) and integer-weighted Robin Hood T-transform quadratic/cubic convexity deficits (`robin_hood_t_transform_quadratic_cubic_deficit`).
   - Complete SOS certifications of the degree-3 and degree-4 Muirhead partition lattices (`muirhead_degree3_partition_lattice_sos`, `muirhead_degree4_partition_lattice_sos`).
   - All-$N$ Chebyshev monotone rearrangement identity (`all_N_chebyshev_monotone_rearrangement_identity`) and universal all-$N$ doubly-stochastic $L^2$ variance contraction identity (`all_N_doubly_stochastic_l2_contraction`).

3. **Aczél–Bellman–Popoviciu Lorentzian-Cone Deficits & Boost Invariance (Theorems 13–17):**
   - Universal all-$N$ Aczél cleared SOS identity + future-cone unsquared sign certificate (`aczel_all_N_lorentzian_cone_sos`) and direct uncancelled all-$N$ bound handling both $A_2 = 0$ and $A_2 > 0$ (`aczel_all_N_uncancelled_direct_bound`).
   - All-$N$ Bellman Minkowski–Lorentz reverse triangle inequality (`bellman_all_N_minkowski_lorentz_triangle`), rational Pythagorean Lorentz-boost invariance (`lorentz_rational_boost_invariance`), and Popoviciu (1959) conjugate-exponent $(p=3, q=3/2)$ Lorentzian–Hölder factorization (`popoviciu_lorentzian_holder_cubic_sos`).

4. **Rado–Popoviciu Incremental AM–GM Towers (Theorems 18–21):**
   - Exact cleared SOS factorizations with equality biconditionals for Rado's additive ($n=3, 4$) and Popoviciu's multiplicative ($n=3, 4$) incremental AM–GM refinements (`rado_incremental_amgm_n3_sos`, `rado_incremental_amgm_n4_sos`, `popoviciu_incremental_amgm_n3_sos`, `popoviciu_incremental_amgm_n4_sos`).

5. **Vasc–Schur–Motzkin–Choi–Lam Positivity Cones (Theorems 22–26):**
   - Vasc's (Cîrtoaje) global 3-square cyclic SOS (`vasc_quartic_cyclic_three_square_sos`) and exact algebraic factorization $7(t^2+3)(t^3+t^2-2t-1)^2$ certifying non-equilateral vanishing at all three heptagon roots $2\cos(2k\pi/7)$ (`vasc_heptagon_non_equilateral_root_zero`).
   - Global real degree-4 Schur 2-square SOS (`schur_degree_four_global_two_square_sos`), Motzkin's Hilbert-17th-problem 3-square multiplier SOS with exact $(\pm 1, \pm 1)$ zero characterization (`motzkin_hilbert17_three_square_multiplier_sos`), and Choi–Lam's ternary sextic plus all-$N$ cyclic Laplacian cone (`choi_lam_and_all_N_cyclic_laplacian_cone`).

## Verification & Reproducibility

```bash
# 1. Lean 4.36.0 build + strict 26/26 distinct source-matched core-axiom audit
cd lean
lake build
lake env lean AuditAxioms.lean

# 2. Maximally hardened zero-float SymPy & pytest verification
cd ..
python scripts/verify_zero_float.py
pytest -v tests/test_cyclic_majorization_geometry.py

# 3. Isolated 35-digit mpmath Figure 1 coordinates
python scripts/compute_fig1_coords.py
```

## Licensing & Attribution

- **Manuscript (`paper/`):** CC-BY-4.0
- **Lean 4 formalization & Python verification code (`lean/`, `scripts/`, `tests/`):** MIT License
- **AI Assistance Disclosure:** Formal verification engineering, symbolic verification scripts, and manuscript typesetting were prepared with assistance from Google Antigravity, with every theorem machine-checked by the Lean 4.36.0 kernel and independently verified by exact integer/rational SymPy algebra.
