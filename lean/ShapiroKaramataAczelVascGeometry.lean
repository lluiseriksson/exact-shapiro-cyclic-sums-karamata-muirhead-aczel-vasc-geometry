/-!
# Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry

Standalone zero-Mathlib Lean 4.36.0 formalization (`-DwarningAsError=true`, `0 sorry`,
core axioms only) of 26 exact division-free integer SOS, cleared-denominator, and
strictly-positive integer refutation theorems across five classical pillars:

- Section 2 (Theorems 1-6): Nesbitt (n=3), Mordell-Shapiro (n=4), Shapiro (n=5),
  all-N Lagrange-Cauchy-Schwarz SOS, and exact strictly-positive integer refutations
  of Shapiro's conjecture at the sharp even (n=14) and odd (n=25) thresholds.
- Section 3 (Theorems 7-12): All-N Karamata Abel-summation majorization, Robin Hood
  T-transform convexity deficits, Muirhead degree-3 and degree-4 partition lattices,
  all-N Chebyshev monotone rearrangement, and all-N doubly-stochastic L^2 contraction.
- Section 4 (Theorems 13-17): All-N Aczel Lorentzian-cone SOS & direct uncancelled
  bound, all-N Bellman Minkowski-Lorentz reverse triangle law, rational Lorentz-boost
  invariance, and Popoviciu (1959) conjugate-exponent (p=3, q=3/2) Lorentzian-Holder SOS.
- Section 5 (Theorems 18-21): Rado (n=3, 4) additive and Popoviciu (n=3, 4)
  multiplicative incremental AM-GM tower identities with exact equality biconditionals.
- Section 6 (Theorems 22-26): Vasc (Cirtoaje) quartic cyclic 3-square SOS and exact
  heptagon root identity, global real Schur degree-4 2-square SOS, Motzkin Hilbert-17
  3-square multiplier SOS with exact sign/zero characterization, and Choi-Lam sextic
  plus all-N cyclic Laplacian cone.
-/

namespace ShapiroKaramataAczelVascGeometry

-- ============================================================================
-- SECTION 1: Core Exact Integer & Finite-Sum Primitives
-- ============================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_eq_zero_int {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x ^ 2 := by
      have hsq : x ^ 2 = x * x := by grind
      rw [hsq]
      by_cases hlt : 0 < x
      · exact Int.mul_pos hlt hlt
      · have hneg : 0 < -x := by omega
        have hm : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have heq : (-x) * (-x) = x * x := by grind
        omega
    omega

private theorem mul_pos_eq_zero_right {a b : Int} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · exact absurd h (Int.mul_ne_zero (by omega) hb)

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- 1-indexed double sum over strict pairs `1 ≤ i < j ≤ n`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

private theorem sum1_nonneg {f : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := sum1_nonneg n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega

private theorem sumPairs_nonneg {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n
  | 0, _ => by simp [sumPairs]
  | n + 1, h => by
    simp only [sumPairs]
    have h1 := sumPairs_nonneg n (fun i j hi hij hjn => h i j hi hij (by omega))
    have h2 := sum1_nonneg n (fun i hi1 hin => h i (n + 1) hi1 (by omega) (by omega))
    omega

private theorem sum1_add (f g : Nat → Int) :
    ∀ n : Nat, sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, sum1, sum1_add f g n]; omega

private theorem sum1_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, ← sum1_mul_left c f n]; grind

private theorem sum1_congr {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum1, sum1, sum1_congr n (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem sum1_swap (F : Nat → Nat → Int) :
    ∀ m n : Nat, sum1 (fun i => sum1 (fun j => F i j) n) m = sum1 (fun j => sum1 (fun i => F i j) m) n
  | 0, n => by
    simp only [sum1]
    induction n with
    | zero => simp [sum1]
    | succ r ihr => simp only [sum1, ← ihr]; omega
  | m + 1, n => by
    rw [sum1, sum1_swap F m n]
    have hstep : ∀ k : Nat,
        sum1 (fun j => sum1 (fun i => F i j) m) k + sum1 (fun j => F (m + 1) j) k
          = sum1 (fun j => sum1 (fun i => F i j) m + F (m + 1) j) k := by
      intro k; exact (sum1_add _ _ k).symm
    rw [hstep n]
    rfl

-- ============================================================================
-- SECTION 2: Shapiro Cyclic Sums (n = 3, 4, 5), All-N Lagrange CS,
-- and Exact Strictly-Positive Integer Refutations (n = 14, 25) (Theorems 1-6)
-- ============================================================================

/-- **Theorem 1** (`nesbitt_n3_exact_sos`):
    Exact cleared 3-term SOS identity for Nesbitt's (1903) inequality `∑ a/(b+c) ≥ 3/2`:
    `2*(a*(a+b)*(c+a) + b*(b+c)*(a+b) + c*(c+a)*(b+c)) - 3*(a+b)*(b+c)*(c+a)
     = (a+b)*(a-b)^2 + (b+c)*(b-c)^2 + (c+a)*(c-a)^2 ≥ 0`,
    with exact biconditional equality iff `a = b ∧ b = c` for `a, b, c > 0`. -/
theorem nesbitt_n3_exact_sos (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 ∧
    3 * (a + b) * (b + c) * (c + a)
      ≤ 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c)) ∧
    (2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        = 3 * (a + b) * (b + c) * (c + a) ↔ a = b ∧ b = c) := by
  have hid : 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by grind
  have h1 : 0 ≤ (a + b) * (a - b) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h2 : 0 ≤ (b + c) * (b - c) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h3 : 0 ≤ (c + a) * (c - a) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have z1 : (a + b) * (a - b) ^ 2 = 0 := by omega
    have z2 : (b + c) * (b - c) ^ 2 = 0 := by omega
    have e1 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) z1)
    have e2 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) z2)
    omega
  · rintro ⟨rfl, rfl⟩; grind

/-- **Theorem 2** (`mordell_shapiro_n4_cauchy_schwarz_sos`):
    Exact 2-square SOS certifying Mordell-Shapiro (`n = 4`):
    `(a + b + c + d)^2 - 2*(a*(b+c) + b*(c+d) + c*(d+a) + d*(a+b)) = (a - c)^2 + (b - d)^2 ≥ 0`,
    with exact biconditional equality iff `a = c ∧ b = d`. Combined with Cauchy-Schwarz
    (Theorem 4), this certifies `∑_{cyc} x_i / (x_{i+1} + x_{i+2}) ≥ 2`. -/
theorem mordell_shapiro_n4_cauchy_schwarz_sos (a b c d : Int) :
    (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 ∧
    2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b)) ≤ (a + b + c + d) ^ 2 ∧
    ((a + b + c + d) ^ 2 = 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      ↔ a = c ∧ b = d) := by
  have hid : (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 := by grind
  have h1 := sq_nonneg_int (a - c)
  have h2 := sq_nonneg_int (b - d)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have e1 := sq_eq_zero_int (by omega : (a - c) ^ 2 = 0)
    have e2 := sq_eq_zero_int (by omega : (b - d) ^ 2 = 0)
    omega
  · rintro ⟨rfl, rfl⟩; grind

/-- **Theorem 3** (`shapiro_n5_all_pairs_sos`):
    Exact 10-square all-pairs SOS certifying Shapiro's cyclic inequality for `n = 5`:
    `4*(x₁+x₂+x₃+x₄+x₅)^2 - 10*(x₁*(x₂+x₃) + x₂*(x₃+x₄) + x₃*(x₄+x₅) + x₄*(x₅+x₁) + x₅*(x₁+x₂))
     = ∑_{1 ≤ i < j ≤ 5} (x_i - x_j)^2 ≥ 0`,
    with exact biconditional equality iff `x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ ∧ x₄ = x₅`. -/
theorem shapiro_n5_all_pairs_sos (x₁ x₂ x₃ x₄ x₅ : Int) :
    let S := x₁ + x₂ + x₃ + x₄ + x₅;
    let Q := x₁ * (x₂ + x₃) + x₂ * (x₃ + x₄) + x₃ * (x₄ + x₅) + x₄ * (x₅ + x₁) + x₅ * (x₁ + x₂);
    let pairs := (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2;
    4 * S ^ 2 - 10 * Q = pairs ∧
    10 * Q ≤ 4 * S ^ 2 ∧
    (4 * S ^ 2 = 10 * Q ↔ x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ ∧ x₄ = x₅) := by
  dsimp only
  have hid : 4 * (x₁ + x₂ + x₃ + x₄ + x₅) ^ 2
        - 10 * (x₁ * (x₂ + x₃) + x₂ * (x₃ + x₄) + x₃ * (x₄ + x₅) + x₄ * (x₅ + x₁) + x₅ * (x₁ + x₂))
      = (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2 := by grind
  have h1 := sq_nonneg_int (x₁ - x₂); have h2 := sq_nonneg_int (x₁ - x₃)
  have h3 := sq_nonneg_int (x₁ - x₄); have h4 := sq_nonneg_int (x₁ - x₅)
  have h5 := sq_nonneg_int (x₂ - x₃); have h6 := sq_nonneg_int (x₂ - x₄)
  have h7 := sq_nonneg_int (x₂ - x₅); have h8 := sq_nonneg_int (x₃ - x₄)
  have h9 := sq_nonneg_int (x₃ - x₅); have h10 := sq_nonneg_int (x₄ - x₅)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have e1 := sq_eq_zero_int (by omega : (x₁ - x₂) ^ 2 = 0)
    have e2 := sq_eq_zero_int (by omega : (x₂ - x₃) ^ 2 = 0)
    have e3 := sq_eq_zero_int (by omega : (x₃ - x₄) ^ 2 = 0)
    have e4 := sq_eq_zero_int (by omega : (x₄ - x₅) ^ 2 = 0)
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; grind

/-- **Theorem 4** (`all_N_weighted_cauchy_schwarz_lagrange`):
    Universal all-`N` Lagrange-Cauchy-Schwarz identity over `Int`:
    `(∑ u_i^2)*(∑ v_i^2) - (∑ u_i*v_i)^2 = ∑_{1 ≤ i < j ≤ N} (u_i*v_j - u_j*v_i)^2 ≥ 0`. -/
theorem all_N_weighted_cauchy_schwarz_lagrange (u v : Nat → Int) (N : Nat) :
    sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N - (sum1 (fun i => u i * v i) N) ^ 2
      = sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) N ∧
    (sum1 (fun i => u i * v i) N) ^ 2
      ≤ sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N := by
  have hid : ∀ m : Nat,
      sum1 (fun i => u i ^ 2) m * sum1 (fun i => v i ^ 2) m - (sum1 (fun i => u i * v i) m) ^ 2
        = sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1, sumPairs]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sumPairs, ← ihr]
      have hline : ∀ (a b : Int) (k : Nat),
          sum1 (fun i => (u i * b - a * v i) ^ 2) k
            = b ^ 2 * sum1 (fun i => u i ^ 2) k - 2 * a * b * sum1 (fun i => u i * v i) k
              + a ^ 2 * sum1 (fun i => v i ^ 2) k := by
        intro a b k
        induction k with
        | zero => simp [sum1]
        | succ t iht => rw [sum1, sum1, sum1, sum1, iht]; grind
      rw [hline (u (r + 1)) (v (r + 1)) r]; grind
  have hnn : 0 ≤ sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) N :=
    sumPairs_nonneg N (fun i j _ _ _ => sq_nonneg_int _)
  exact ⟨hid N, by have h := hid N; omega⟩

/-- Exact division-free rational arithmetic accumulator `(num, den)` representing `num / den`
    on `Int × Int` via exact cross-multiplication (pure structural kernel arithmetic, zero division). -/
def addFrac (p q : Int × Int) : Int × Int :=
  (p.1 * q.2 + q.1 * p.2, p.2 * q.2)

/-- Structural recursion helper for `shapiroSumExact` over `rem` remaining terms starting at index `i`. -/
def shapiroSumGo (xs : List Int) (n : Nat) : Nat → Nat → Int × Int → Int × Int
  | 0, _, acc => acc
  | r + 1, i, acc =>
    let xi := xs.getD i 0
    let d := xs.getD ((i + 1) % n) 0 + xs.getD ((i + 2) % n) 0
    shapiroSumGo xs n r (i + 1) (addFrac acc (xi, d))

/-- Exact Shapiro cyclic sum `∑_{i=0}^{n-1} x_i / (x_{i+1} + x_{i+2})` returned as an
    exact division-free cross-multiplied integer pair `(num, den)` for a list `xs : List Int`. -/
def shapiroSumExact (xs : List Int) : Int × Int :=
  shapiroSumGo xs xs.length xs.length 0 (0, 1)

/-- Shifted Troesch (1985) strictly positive 14-tuple refuting Shapiro's conjecture for even `n = 14`. -/
def shapiroWitness14 : List Int :=
  [1, 4201, 201, 4201, 401, 4101, 501, 3901, 401, 3801, 201, 3801, 1, 4001]

/-- Shifted Daykin (1971) strictly positive 25-tuple refuting Shapiro's conjecture for odd `n = 25`. -/
def shapiroWitness25 : List Int :=
  [1, 426, 1, 506, 1, 601, 71, 646, 206, 581, 296, 466, 321,
   356, 316, 261, 301, 181, 291, 116, 291, 61, 311, 16, 356]

/-- **Theorem 5** (`shapiro_n14_strictly_positive_refutation`):
    Exact strictly-positive integer refutation of Shapiro's cyclic inequality at the sharp even
    threshold `n = 14`: every entry of `shapiroWitness14` is strictly positive, its cross-multiplied
    exact denominator is positive, and its exact cyclic sum satisfies `S₁₄ < 7` (`num < 7 * den`). -/
theorem shapiro_n14_strictly_positive_refutation :
    shapiroWitness14.length = 14 ∧
    shapiroWitness14.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness14).2 ∧
    (shapiroSumExact shapiroWitness14).1 < 7 * (shapiroSumExact shapiroWitness14).2 := by
  decide

/-- **Theorem 6** (`shapiro_n25_strictly_positive_odd_refutation`):
    Exact strictly-positive integer refutation of Shapiro's cyclic inequality at the sharp odd
    threshold `n = 25`: every entry of `shapiroWitness25` is strictly positive, its cross-multiplied
    exact denominator is positive, and its exact cyclic sum satisfies `S₂₅ < 25/2` (`2 * num < 25 * den`). -/
theorem shapiro_n25_strictly_positive_odd_refutation :
    shapiroWitness25.length = 25 ∧
    shapiroWitness25.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness25).2 ∧
    2 * (shapiroSumExact shapiroWitness25).1 < 25 * (shapiroSumExact shapiroWitness25).2 := by
  decide

-- ============================================================================
-- SECTION 3: Karamata-Muirhead Majorization, Chebyshev & Doubly-Stochastic
-- Contraction (Theorems 7-12)
-- ============================================================================

/-- **Theorem 7** (`all_N_karamata_abel_summation_majorization`):
    Universal all-`N` Karamata (1932) discrete Abel-summation majorization identity and inequality:
    for any `N : Nat` (sums of length `N + 1`), any slope sequence `c : Nat → Int`, and sequences `x, y : Nat → Int`,
    (i) `∑_{i=1}^{N+1} c_i*(x_i - y_i) = c_{N+1}*(S_x(N+1) - S_y(N+1)) + ∑_{k=1}^{N} (c_k - c_{k+1})*(S_x(k) - S_y(k))`;
    (ii) If `c` is nonincreasing (`c_{k+1} ≤ c_k` for `1 ≤ k ≤ N`), all prefix sums satisfy `S_y(k) ≤ S_x(k)`,
         and total sums agree (`S_x(N+1) = S_y(N+1)`), then `0 ≤ ∑_{i=1}^{N+1} c_i*(x_i - y_i)`. -/
theorem all_N_karamata_abel_summation_majorization (c x y : Nat → Int) (N : Nat) :
    sum1 (fun i => c i * (x i - y i)) (N + 1)
      = c (N + 1) * (sum1 x (N + 1) - sum1 y (N + 1))
        + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N ∧
    ((∀ k, 1 ≤ k → k ≤ N → c (k + 1) ≤ c k) →
     (∀ k, 1 ≤ k → k ≤ N → sum1 y k ≤ sum1 x k) →
     sum1 x (N + 1) = sum1 y (N + 1) →
     0 ≤ sum1 (fun i => c i * (x i - y i)) (N + 1)) := by
  have hid : ∀ m : Nat,
      sum1 (fun i => c i * (x i - y i)) (m + 1)
        = c (m + 1) * (sum1 x (m + 1) - sum1 y (m + 1))
          + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr =>
      have h1 : sum1 (fun i => c i * (x i - y i)) (r + 2)
          = sum1 (fun i => c i * (x i - y i)) (r + 1) + c (r + 2) * (x (r + 2) - y (r + 2)) := rfl
      have h2 : sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) (r + 1)
          = sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) r
            + (c (r + 1) - c (r + 2)) * (sum1 x (r + 1) - sum1 y (r + 1)) := rfl
      have hx : sum1 x (r + 2) = sum1 x (r + 1) + x (r + 2) := rfl
      have hy : sum1 y (r + 2) = sum1 y (r + 1) + y (r + 2) := rfl
      rw [h1, h2, ihr, hx, hy]; grind
  refine ⟨hid N, ?_⟩
  intro hc hpref htot
  rw [hid N, htot]
  have hnn : 0 ≤ sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N :=
    sum1_nonneg N (fun k hk1 hkN =>
      Int.mul_nonneg (by have := hc k hk1 hkN; omega) (by have := hpref k hk1 hkN; omega))
  grind

/-- **Theorem 8** (`robin_hood_t_transform_quadratic_cubic_deficit`):
    Exact integer-weighted Hardy-Littlewood-Polya T-transform (Robin Hood transfer)
    `x' = u*x₁ + v*x₂`, `y' = v*x₁ + u*x₂`, `W = u + v` for `u, v ≥ 0`:
    (i) Quadratic deficit: `W^2*(x₁^2 + x₂^2) - (x'^2 + y'^2) = 2*u*v*(x₁ - x₂)^2 ≥ 0`;
    (ii) Cubic deficit (for `0 ≤ x₁ + x₂`): `W^3*(x₁^3 + x₂^3) - (x'^3 + y'^3) = 3*u*v*W*(x₁ + x₂)*(x₁ - x₂)^2 ≥ 0`. -/
theorem robin_hood_t_transform_quadratic_cubic_deficit (u v x₁ x₂ : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let W := u + v;
    let xp := u * x₁ + v * x₂;
    let yp := v * x₁ + u * x₂;
    W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - (xp ^ 2 + yp ^ 2) = 2 * u * v * (x₁ - x₂) ^ 2 ∧
    xp ^ 2 + yp ^ 2 ≤ W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) ∧
    W ^ 3 * (x₁ ^ 3 + x₂ ^ 3) - (xp ^ 3 + yp ^ 3) = 3 * u * v * W * (x₁ + x₂) * (x₁ - x₂) ^ 2 ∧
    (0 ≤ x₁ + x₂ → xp ^ 3 + yp ^ 3 ≤ W ^ 3 * (x₁ ^ 3 + x₂ ^ 3)) := by
  dsimp only
  have hq : (u + v) ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - ((u * x₁ + v * x₂) ^ 2 + (v * x₁ + u * x₂) ^ 2)
      = 2 * u * v * (x₁ - x₂) ^ 2 := by grind
  have hc : (u + v) ^ 3 * (x₁ ^ 3 + x₂ ^ 3) - ((u * x₁ + v * x₂) ^ 3 + (v * x₁ + u * x₂) ^ 3)
      = 3 * u * v * (u + v) * (x₁ + x₂) * (x₁ - x₂) ^ 2 := by grind
  have hq_nn : 0 ≤ 2 * u * v * (x₁ - x₂) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hv) (sq_nonneg_int _)
  refine ⟨hq, by omega, hc, ?_⟩
  intro hsum
  have hc_nn : 0 ≤ 3 * u * v * (u + v) * (x₁ + x₂) * (x₁ - x₂) ^ 2 :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hv) (by omega)) hsum)
      (sq_nonneg_int _)
  omega

/-- **Theorem 9** (`muirhead_degree3_partition_lattice_sos`):
    Exact SOS certification of the complete degree-3 Muirhead (1903) partition lattice
    `(3,0,0) ≻ (2,1,0) ≻ (1,1,1)` for `x, y, z > 0`:
    (i) `2*(x^3+y^3+z^3) - (x^2*y+x*y^2+y^2*z+y*z^2+z^2*x+z*x^2) = (x+y)*(x-y)^2 + (y+z)*(y-z)^2 + (z+x)*(z-x)^2 ≥ 0`;
    (ii) `(x^2*y+x*y^2+y^2*z+y*z^2+z^2*x+z*x^2) - 6*x*y*z = x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2 ≥ 0`;
    with exact equilateral biconditionals `x = y ∧ y = z` on both edges. -/
theorem muirhead_degree3_partition_lattice_sos (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m300 := 2 * (x ^ 3 + y ^ 3 + z ^ 3);
    let m210 := x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2;
    let m111 := 6 * x * y * z;
    m300 - m210 = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 ∧
    m210 ≤ m300 ∧
    (m300 = m210 ↔ x = y ∧ y = z) ∧
    m210 - m111 = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ∧
    m111 ≤ m210 ∧
    (m210 = m111 ↔ x = y ∧ y = z) := by
  dsimp only
  have hid1 : 2 * (x ^ 3 + y ^ 3 + z ^ 3)
        - (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2)
      = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 := by grind
  have hid2 : (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2) - 6 * x * y * z
      = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by grind
  have a1 : 0 ≤ (x + y) * (x - y) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have a2 : 0 ≤ (y + z) * (y - z) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have a3 : 0 ≤ (z + x) * (z - x) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have b1 : 0 ≤ x * (y - z) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have b2 : 0 ≤ y * (z - x) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have b3 : 0 ≤ z * (x - y) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  refine ⟨hid1, by omega, ?_, hid2, by omega, ?_⟩
  · constructor
    · intro heq
      have e1 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) (by omega : (x + y) * (x - y) ^ 2 = 0))
      have e2 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) (by omega : (y + z) * (y - z) ^ 2 = 0))
      omega
    · rintro ⟨rfl, rfl⟩; grind
  · constructor
    · intro heq
      have e1 := sq_eq_zero_int (mul_pos_eq_zero_right hx (by omega : x * (y - z) ^ 2 = 0))
      have e2 := sq_eq_zero_int (mul_pos_eq_zero_right hz (by omega : z * (x - y) ^ 2 = 0))
      omega
    · rintro ⟨rfl, rfl⟩; grind

/-- **Theorem 10** (`muirhead_degree4_partition_lattice_sos`):
    Exact SOS certification of all three covering relations in the degree-4 Muirhead (1903)
    partition lattice `(4,0,0) ≻ (3,1,0) ≻ (2,2,0) ≻ (2,1,1)` for `x, y, z ≥ 0`:
    (i) `m400 - m310 = ∑_{cyc} (x^2 + x*y + y^2)*(x - y)^2 ≥ 0`;
    (ii) `m310 - m220 = ∑_{cyc} x*y*(x - y)^2 ≥ 0`;
    (iii) `m220 - m211 = ∑_{cyc} x^2*(y - z)^2 ≥ 0`. -/
theorem muirhead_degree4_partition_lattice_sos (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let m400 := 2 * (x ^ 4 + y ^ 4 + z ^ 4);
    let m310 := x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3;
    let m220 := 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2);
    let m211 := 2 * x * y * z * (x + y + z);
    m400 - m310 = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 ∧
    m310 ≤ m400 ∧
    m310 - m220 = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 ∧
    m220 ≤ m310 ∧
    m220 - m211 = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 ∧
    m211 ≤ m220 := by
  dsimp only
  have h1 : 2 * (x ^ 4 + y ^ 4 + z ^ 4)
        - (x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3)
      = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 := by grind
  have h2 : (x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3)
        - 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)
      = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 := by grind
  have h3 : 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - 2 * x * y * z * (x + y + z)
      = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 := by grind
  have q1 : 0 ≤ (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 :=
    Int.mul_nonneg (by have := sq_nonneg_int x; have := sq_nonneg_int y; have := Int.mul_nonneg hx hy; omega) (sq_nonneg_int _)
  have q2 : 0 ≤ (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2 :=
    Int.mul_nonneg (by have := sq_nonneg_int y; have := sq_nonneg_int z; have := Int.mul_nonneg hy hz; omega) (sq_nonneg_int _)
  have q3 : 0 ≤ (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 :=
    Int.mul_nonneg (by have := sq_nonneg_int z; have := sq_nonneg_int x; have := Int.mul_nonneg hz hx; omega) (sq_nonneg_int _)
  have r1 : 0 ≤ x * y * (x - y) ^ 2 := Int.mul_nonneg (Int.mul_nonneg hx hy) (sq_nonneg_int _)
  have r2 : 0 ≤ y * z * (y - z) ^ 2 := Int.mul_nonneg (Int.mul_nonneg hy hz) (sq_nonneg_int _)
  have r3 : 0 ≤ z * x * (z - x) ^ 2 := Int.mul_nonneg (Int.mul_nonneg hz hx) (sq_nonneg_int _)
  have s1 : 0 ≤ x ^ 2 * (y - z) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have s2 : 0 ≤ y ^ 2 * (z - x) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have s3 : 0 ≤ z ^ 2 * (x - y) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  exact ⟨h1, by omega, h2, by omega, h3, by omega⟩

/-- **Theorem 11** (`all_N_chebyshev_monotone_rearrangement_identity`):
    Universal all-`N` Chebyshev sum identity:
    `N * ∑ a_i*b_i - (∑ a_i)*(∑ b_i) = ∑_{1 ≤ i < j ≤ N} (a_i - a_j)*(b_i - b_j)`,
    certifying nonnegativity for similarly ordered sequences and nonpositivity for oppositely ordered sequences. -/
theorem all_N_chebyshev_monotone_rearrangement_identity (a b : Nat → Int) (N : Nat) :
    (N : Int) * sum1 (fun i => a i * b i) N - sum1 a N * sum1 b N
      = sumPairs (fun i j => (a i - a j) * (b i - b j)) N ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → 0 ≤ (a i - a j) * (b i - b j)) →
      sum1 a N * sum1 b N ≤ (N : Int) * sum1 (fun i => a i * b i) N) ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → (a i - a j) * (b i - b j) ≤ 0) →
      (N : Int) * sum1 (fun i => a i * b i) N ≤ sum1 a N * sum1 b N) := by
  have hid : ∀ m : Nat,
      (m : Int) * sum1 (fun i => a i * b i) m - sum1 a m * sum1 b m
        = sumPairs (fun i j => (a i - a j) * (b i - b j)) m := by
    intro m
    induction m with
    | zero => simp [sum1, sumPairs]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sumPairs, ← ihr]
      have hline : ∀ (u v : Int) (k : Nat),
          sum1 (fun i => (a i - u) * (b i - v)) k
            = sum1 (fun i => a i * b i) k - v * sum1 a k - u * sum1 b k + (k : Int) * u * v := by
        intro u v k
        induction k with
        | zero => simp [sum1]
        | succ t iht =>
          rw [sum1, sum1, sum1, sum1, iht]
          have hc : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
          rw [hc]; grind
      have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hline (a (r + 1)) (b (r + 1)) r, hcast]; grind
  refine ⟨hid N, ?_, ?_⟩
  · intro hpos
    have hnn := sumPairs_nonneg N hpos
    have h := hid N; omega
  · intro hneg
    have hnn : 0 ≤ sumPairs (fun i j => -((a i - a j) * (b i - b j))) N :=
      sumPairs_nonneg N (fun i j hi hij hj => by have := hneg i j hi hij hj; omega)
    have hflip : ∀ m : Nat, sumPairs (fun i j => -((a i - a j) * (b i - b j))) m
        = -sumPairs (fun i j => (a i - a j) * (b i - b j)) m := by
      intro m
      induction m with
      | zero => simp [sumPairs]
      | succ r ihr =>
        rw [sumPairs, sumPairs, ihr]
        have hf : ∀ k : Nat, sum1 (fun i => -((a i - a (r + 1)) * (b i - b (r + 1)))) k
            = -sum1 (fun i => (a i - a (r + 1)) * (b i - b (r + 1))) k := by
          intro k
          induction k with
          | zero => simp [sum1]
          | succ t iht => rw [sum1, sum1, iht]; omega
        rw [hf r]; omega
    have h := hid N
    rw [hflip N] at hnn; omega

/-- **Theorem 12** (`all_N_doubly_stochastic_l2_contraction`):
    Universal all-`N` doubly-stochastic `L^2` variance contraction identity:
    for ANY `N : Nat` and ANY nonnegative integer matrix `P : Nat → Nat → Int` with constant
    row and column sums `W` (`∑_j P i j = W` and `∑_i P i j = W`),
    `W^2 * ∑_{j=1}^N x_j^2 - ∑_{i=1}^N (∑_{j=1}^N P i j * x_j)^2
     = ∑_{i=1}^N ∑_{1 ≤ j < k ≤ N} P i j * P i k * (x_j - x_k)^2 ≥ 0`. -/
theorem all_N_doubly_stochastic_l2_contraction (P : Nat → Nat → Int) (x : Nat → Int) (W : Int) (N : Nat)
    (hnnP : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → 0 ≤ P i j)
    (hrow : ∀ i, 1 ≤ i → i ≤ N → sum1 (fun j => P i j) N = W)
    (hcol : ∀ j, 1 ≤ j → j ≤ N → sum1 (fun i => P i j) N = W) :
    W ^ 2 * sum1 (fun j => x j ^ 2) N
        - sum1 (fun i => (sum1 (fun j => P i j * x j) N) ^ 2) N
      = sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N ∧
    sum1 (fun i => (sum1 (fun j => P i j * x j) N) ^ 2) N
      ≤ W ^ 2 * sum1 (fun j => x j ^ 2) N := by
  -- Step 1: Per-row weighted Jensen SOS identity
  have hrow_id : ∀ (p : Nat → Int) (m : Nat),
      sum1 p m * sum1 (fun j => p j * x j ^ 2) m - (sum1 (fun j => p j * x j) m) ^ 2
        = sumPairs (fun j k => p j * p k * (x j - x k) ^ 2) m := by
    intro p m
    induction m with
    | zero => simp [sum1, sumPairs]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sumPairs, ← ihr]
      have hline : ∀ (a b : Int) (k : Nat),
          sum1 (fun j => p j * a * (x j - b) ^ 2) k
            = a * sum1 (fun j => p j * x j ^ 2) k - 2 * a * b * sum1 (fun j => p j * x j) k
              + a * b ^ 2 * sum1 p k := by
        intro a b k
        induction k with
        | zero => simp [sum1]
        | succ t iht => rw [sum1, sum1, sum1, sum1, iht]; grind
      rw [hline (p (r + 1)) (x (r + 1)) r]; grind
  -- Step 2: Sum per-row identity over i = 1..N using row sums = W
  have hsum_rows :
      sum1 (fun i => W * sum1 (fun j => P i j * x j ^ 2) N - (sum1 (fun j => P i j * x j) N) ^ 2) N
        = sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N := by
    apply sum1_congr N
    intro i hi1 hiN
    rw [← hrow i hi1 hiN]
    exact hrow_id (P i) N
  -- Step 3: Split sum of difference and swap double sum using column sums = W
  have hsplit : ∀ (f g : Nat → Int) (m : Nat),
      sum1 (fun i => f i - g i) m = sum1 f m - sum1 g m := by
    intro f g m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, ihr]; omega
  rw [hsplit] at hsum_rows
  have hswap : sum1 (fun i => W * sum1 (fun j => P i j * x j ^ 2) N) N = W ^ 2 * sum1 (fun j => x j ^ 2) N := by
    rw [← sum1_mul_left W (fun i => sum1 (fun j => P i j * x j ^ 2) N) N]
    rw [sum1_swap (fun i j => P i j * x j ^ 2) N N]
    have hinner : sum1 (fun j => sum1 (fun i => P i j * x j ^ 2) N) N
        = sum1 (fun j => W * x j ^ 2) N := by
      apply sum1_congr N
      intro j hj1 hjN
      have hfac : ∀ m : Nat, sum1 (fun i => P i j * x j ^ 2) m = sum1 (fun i => P i j) m * x j ^ 2 := by
        intro m
        induction m with
        | zero => simp [sum1]
        | succ r ihr => rw [sum1, sum1, ihr]; grind
      rw [hfac N, hcol j hj1 hjN]
    rw [hinner, ← sum1_mul_left W (fun j => x j ^ 2) N]; grind
  rw [hswap] at hsum_rows
  have hnn : 0 ≤ sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N :=
    sum1_nonneg N (fun i hi1 hiN =>
      sumPairs_nonneg N (fun j k hj1 hjk hkN =>
        Int.mul_nonneg
          (Int.mul_nonneg (hnnP i j hi1 hiN hj1 (by omega)) (hnnP i k hi1 hiN (by omega) hkN))
          (sq_nonneg_int _)))
  exact ⟨hsum_rows, by omega⟩

-- ============================================================================
-- SECTION 4: Aczel-Bellman-Popoviciu Lorentzian-Cone Deficits & Boost
-- Invariance (Theorems 13-17)
-- ============================================================================

/-- **Theorem 13** (`aczel_all_N_lorentzian_cone_sos`):
    Universal all-`N` Aczel (1956) Lorentzian-cone exact cleared SOS identity and future-cone
    sign preservation: setting `A₂ = ∑ a_i^2`, `B₂ = ∑ b_i^2`, `AB = ∑ a_i*b_i`,
    (i) `A₂ * ((a₀*b₀ - AB)^2 - (a₀^2 - A₂)*(b₀^2 - B₂))
         = (b₀*A₂ - a₀*AB)^2 + (a₀^2 - A₂) * ∑_{i < j} (a_i*b_j - a_j*b_i)^2 ≥ 0`
        whenever `A₂ ≤ a₀^2`;
    (ii) Future-cone unsquared sign: if `0 ≤ a₀`, `0 ≤ b₀`, `A₂ ≤ a₀^2`, `B₂ ≤ b₀^2`,
         then `AB ≤ a₀*b₀` (certifying `0 ≤ a₀*b₀ - AB`). -/
theorem aczel_all_N_lorentzian_cone_sos (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    let A₂ := sum1 (fun i => a i ^ 2) N;
    let B₂ := sum1 (fun i => b i ^ 2) N;
    let AB := sum1 (fun i => a i * b i) N;
    A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂))
      = (b₀ * A₂ - a₀ * AB) ^ 2 + (a₀ ^ 2 - A₂) * sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N ∧
    0 ≤ A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂)) ∧
    (0 ≤ a₀ → 0 ≤ b₀ → B₂ ≤ b₀ ^ 2 → AB ≤ a₀ * b₀) := by
  dsimp only
  have hlag := (all_N_weighted_cauchy_schwarz_lagrange a b N).1
  have hid : sum1 (fun i => a i ^ 2) N *
        ((a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2
          - (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N))
      = (b₀ * sum1 (fun i => a i ^ 2) N - a₀ * sum1 (fun i => a i * b i) N) ^ 2
        + (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N := by
    rw [← hlag]; grind
  have ht1 := sq_nonneg_int (b₀ * sum1 (fun i => a i ^ 2) N - a₀ * sum1 (fun i => a i * b i) N)
  have hsp : 0 ≤ sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N :=
    sumPairs_nonneg N (fun i j _ _ _ => sq_nonneg_int (a i * b j - a j * b i))
  have ht2 := Int.mul_nonneg (by omega : 0 ≤ a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) hsp
  refine ⟨hid, by omega, ?_⟩
  intro ha0 hb0 hb_cone
  have hcs := (all_N_weighted_cauchy_schwarz_lagrange a b N).2
  have hA2_nn : 0 ≤ sum1 (fun i => a i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
  have hB2_nn : 0 ≤ sum1 (fun i => b i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
  have hprod : sum1 (fun i => a i ^ 2) N * sum1 (fun i => b i ^ 2) N ≤ a₀ ^ 2 * b₀ ^ 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha_cone hB2_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hb_cone (sq_nonneg_int a₀)
    omega
  have hsq_le : (sum1 (fun i => a i * b i) N) ^ 2 ≤ (a₀ * b₀) ^ 2 := by
    have hrew : (a₀ * b₀) ^ 2 = a₀ ^ 2 * b₀ ^ 2 := by grind
    omega
  by_cases hgt : sum1 (fun i => a i * b i) N ≤ a₀ * b₀
  · exact hgt
  · have hpos_ab : 0 ≤ a₀ * b₀ := Int.mul_nonneg ha0 hb0
    have hdiff_pos : 0 < sum1 (fun i => a i * b i) N - a₀ * b₀ := by omega
    have hsum_pos : 0 < sum1 (fun i => a i * b i) N + a₀ * b₀ := by omega
    have hfac : (sum1 (fun i => a i * b i) N) ^ 2 - (a₀ * b₀) ^ 2
        = (sum1 (fun i => a i * b i) N - a₀ * b₀) * (sum1 (fun i => a i * b i) N + a₀ * b₀) := by grind
    have hgt_sq : 0 < (sum1 (fun i => a i * b i) N - a₀ * b₀) * (sum1 (fun i => a i * b i) N + a₀ * b₀) :=
      Int.mul_pos hdiff_pos hsum_pos
    omega

/-- **Theorem 14** (`aczel_all_N_uncancelled_direct_bound`):
    Direct uncancelled all-`N` Aczel (1956) inequality over `Int` (handling both `A₂ = 0` and `A₂ > 0`):
    if `∑ a_i^2 ≤ a₀^2`, then `(a₀^2 - ∑ a_i^2)*(b₀^2 - ∑ b_i^2) ≤ (a₀*b₀ - ∑ a_i*b_i)^2`. -/
theorem aczel_all_N_uncancelled_direct_bound (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      ≤ (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by
  have hA2_nn : 0 ≤ sum1 (fun i => a i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
  by_cases hA0 : sum1 (fun i => a i ^ 2) N = 0
  · have hcs := (all_N_weighted_cauchy_schwarz_lagrange a b N).2
    rw [hA0] at hcs
    have hAB0 : sum1 (fun i => a i * b i) N = 0 := by
      have hsq_nn := sq_nonneg_int (sum1 (fun i => a i * b i) N)
      exact sq_eq_zero_int (by omega)
    rw [hA0, hAB0]
    have hB2_nn : 0 ≤ sum1 (fun i => b i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
    have ha2_nn := sq_nonneg_int a₀
    have hmul : 0 ≤ a₀ ^ 2 * sum1 (fun i => b i ^ 2) N := Int.mul_nonneg ha2_nn hB2_nn
    have hid : (a₀ * b₀ - 0) ^ 2 - (a₀ ^ 2 - 0) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
        = a₀ ^ 2 * sum1 (fun i => b i ^ 2) N := by grind
    omega
  · have hA2_pos : 0 < sum1 (fun i => a i ^ 2) N := by omega
    have hscaled := (aczel_all_N_lorentzian_cone_sos a b a₀ b₀ N ha_cone).2.1
    by_cases hle : (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
        ≤ (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2
    · exact hle
    · have hneg : 0 < (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
          - (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by omega
      have hprod_pos := Int.mul_pos hA2_pos hneg
      have hflip : sum1 (fun i => a i ^ 2) N *
            ((a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
              - (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2)
          = -(sum1 (fun i => a i ^ 2) N *
            ((a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2
              - (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N))) := by grind
      omega

/-- **Theorem 15** (`bellman_all_N_minkowski_lorentz_triangle`):
    Exact all-`N` Bellman (1956) Minkowski-Lorentz reverse triangle inequality:
    writing `Q(a) = a₀^2 - ∑ a_i^2`, `Q(b) = b₀^2 - ∑ b_i^2`, `Q(a+b) = (a₀+b₀)^2 - ∑ (a_i+b_i)^2`,
    and `B(a,b) = a₀*b₀ - ∑ a_i*b_i`:
    (i) `Q(a+b) - Q(a) - Q(b) = 2 * B(a,b)`;
    (ii) On the future Lorentz cone (`a₀, b₀ ≥ 0`, `Q(a) ≥ 0`, `Q(b) ≥ 0`),
         `0 ≤ Q(a+b) - Q(a) - Q(b)` and `4 * Q(a) * Q(b) ≤ (Q(a+b) - Q(a) - Q(b))^2`
         (certifying `sqrt(Q(a)) + sqrt(Q(b)) ≤ sqrt(Q(a+b))`). -/
theorem bellman_all_N_minkowski_lorentz_triangle (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b₀)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2)
    (hb_cone : sum1 (fun i => b i ^ 2) N ≤ b₀ ^ 2) :
    let Qa := a₀ ^ 2 - sum1 (fun i => a i ^ 2) N;
    let Qb := b₀ ^ 2 - sum1 (fun i => b i ^ 2) N;
    let Qab := (a₀ + b₀) ^ 2 - sum1 (fun i => (a i + b i) ^ 2) N;
    let Bab := a₀ * b₀ - sum1 (fun i => a i * b i) N;
    Qab - Qa - Qb = 2 * Bab ∧
    0 ≤ Qab - Qa - Qb ∧
    4 * Qa * Qb ≤ (Qab - Qa - Qb) ^ 2 := by
  dsimp only
  have hsum_sq : ∀ m : Nat,
      sum1 (fun i => (a i + b i) ^ 2) m
        = sum1 (fun i => a i ^ 2) m + 2 * sum1 (fun i => a i * b i) m + sum1 (fun i => b i ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
  have hid : ((a₀ + b₀) ^ 2 - sum1 (fun i => (a i + b i) ^ 2) N)
        - (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) - (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      = 2 * (a₀ * b₀ - sum1 (fun i => a i * b i) N) := by
    rw [hsum_sq N]; grind
  have hsign := (aczel_all_N_lorentzian_cone_sos a b a₀ b₀ N ha_cone).2.2 ha0 hb0 hb_cone
  have hacz := aczel_all_N_uncancelled_direct_bound a b a₀ b₀ N ha_cone
  have hsq4 : (2 * (a₀ * b₀ - sum1 (fun i => a i * b i) N)) ^ 2
      = 4 * (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by grind
  refine ⟨hid, by omega, ?_⟩
  rw [hid, hsq4]
  have h4 : 4 * (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      = 4 * ((a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)) := by grind
  omega

/-- **Theorem 16** (`lorentz_rational_boost_invariance`):
    Exact invariance of Minkowski quadratic form, bilinear form, and Aczel deficit under
    rational Pythagorean Lorentz boosts `(a₀', a₁') = ((p^2+q^2)*a₀ + 2*p*q*a₁, 2*p*q*a₀ + (p^2+q^2)*a₁)`:
    `Q(a') = (p^2 - q^2)^2 * Q(a)`, `B(a', b') = (p^2 - q^2)^2 * B(a, b)`, and
    `B(a', b')^2 - Q(a')*Q(b') = (p^2 - q^2)^4 * (B(a, b)^2 - Q(a)*Q(b))`. -/
theorem lorentz_rational_boost_invariance (a₀ a₁ b₀ b₁ p q : Int) :
    let a₀' := (p ^ 2 + q ^ 2) * a₀ + 2 * p * q * a₁;
    let a₁' := 2 * p * q * a₀ + (p ^ 2 + q ^ 2) * a₁;
    let b₀' := (p ^ 2 + q ^ 2) * b₀ + 2 * p * q * b₁;
    let b₁' := 2 * p * q * b₀ + (p ^ 2 + q ^ 2) * b₁;
    a₀' ^ 2 - a₁' ^ 2 = (p ^ 2 - q ^ 2) ^ 2 * (a₀ ^ 2 - a₁ ^ 2) ∧
    a₀' * b₀' - a₁' * b₁' = (p ^ 2 - q ^ 2) ^ 2 * (a₀ * b₀ - a₁ * b₁) ∧
    (a₀' * b₀' - a₁' * b₁') ^ 2 - (a₀' ^ 2 - a₁' ^ 2) * (b₀' ^ 2 - b₁' ^ 2)
      = (p ^ 2 - q ^ 2) ^ 4 * ((a₀ * b₀ - a₁ * b₁) ^ 2 - (a₀ ^ 2 - a₁ ^ 2) * (b₀ ^ 2 - b₁ ^ 2)) := by
  dsimp only
  have h1 : ((p ^ 2 + q ^ 2) * a₀ + 2 * p * q * a₁) ^ 2 - (2 * p * q * a₀ + (p ^ 2 + q ^ 2) * a₁) ^ 2
      = (p ^ 2 - q ^ 2) ^ 2 * (a₀ ^ 2 - a₁ ^ 2) := by grind
  have h2 : ((p ^ 2 + q ^ 2) * b₀ + 2 * p * q * b₁) ^ 2 - (2 * p * q * b₀ + (p ^ 2 + q ^ 2) * b₁) ^ 2
      = (p ^ 2 - q ^ 2) ^ 2 * (b₀ ^ 2 - b₁ ^ 2) := by grind
  have h3 : ((p ^ 2 + q ^ 2) * a₀ + 2 * p * q * a₁) * ((p ^ 2 + q ^ 2) * b₀ + 2 * p * q * b₁)
        - (2 * p * q * a₀ + (p ^ 2 + q ^ 2) * a₁) * (2 * p * q * b₀ + (p ^ 2 + q ^ 2) * b₁)
      = (p ^ 2 - q ^ 2) ^ 2 * (a₀ * b₀ - a₁ * b₁) := by grind
  refine ⟨h1, h3, ?_⟩
  rw [h1, h2, h3]; grind

/-- **Theorem 17** (`popoviciu_lorentzian_holder_cubic_sos`):
    Exact Popoviciu (1959) conjugate-exponent `(p = 3, q = 3/2)` Lorentzian-Holder inequality
    (setting `b_k = y_k^2` so `b_k^(3/2) = y_k^3`): for `0 ≤ a₁ ≤ a₀` and `0 ≤ y₁ ≤ y₀`,
    `(a₀*y₀^2 - a₁*y₁^2)^3 - (a₀^3 - a₁^3)*(y₀^3 - y₁^3)^2
     = (a₀*y₁ - a₁*y₀)^2 * (a₀*y₁*(y₀^3 - y₁^3) + a₁*y₀*(y₀^3 - y₁^3) + y₀*y₁*(a₀*y₀^2 - a₁*y₁^2)) ≥ 0`,
    with exact proportionality biconditional `a₀*y₁ = a₁*y₀` when `0 < a₁, 0 < y₁, y₁ < y₀`. -/
theorem popoviciu_lorentzian_holder_cubic_sos (a₀ a₁ y₀ y₁ : Int)
    (ha1 : 0 ≤ a₁) (ha : a₁ ≤ a₀) (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₀) :
    (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2
      = (a₀ * y₁ - a₁ * y₀) ^ 2 *
          (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) ∧
    (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ≤ (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 ∧
    (0 < a₁ → 0 < y₁ → y₁ < y₀ →
      ((a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 = (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ↔ a₀ * y₁ = a₁ * y₀)) := by
  have hid : (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2
      = (a₀ * y₁ - a₁ * y₀) ^ 2 *
          (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) := by
    grind
  have hy3_nn : 0 ≤ y₀ ^ 3 - y₁ ^ 3 := by
    have hf : y₀ ^ 3 - y₁ ^ 3 = (y₀ - y₁) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by grind
    rw [hf]
    exact Int.mul_nonneg (by omega)
      (by have := sq_nonneg_int y₀; have := sq_nonneg_int y₁; have := Int.mul_nonneg (by omega : 0 ≤ y₀) hy1; omega)
  have hay2_nn : 0 ≤ a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2 := by
    have h1 : y₁ ^ 2 ≤ y₀ ^ 2 := by
      have hf : y₀ ^ 2 - y₁ ^ 2 = (y₀ - y₁) * (y₀ + y₁) := by grind
      have hp := Int.mul_nonneg (by omega : 0 ≤ y₀ - y₁) (by omega : 0 ≤ y₀ + y₁)
      omega
    have hm1 := Int.mul_le_mul_of_nonneg_left h1 ha1
    have hm2 := Int.mul_le_mul_of_nonneg_right ha (sq_nonneg_int y₀)
    omega
  have hfac_nn : 0 ≤ a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := by
    have t1 : 0 ≤ a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_nonneg (Int.mul_nonneg (by omega) hy1) hy3_nn
    have t2 : 0 ≤ a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_nonneg (Int.mul_nonneg ha1 (by omega)) hy3_nn
    have t3 : 0 ≤ y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := Int.mul_nonneg (Int.mul_nonneg (by omega) hy1) hay2_nn
    omega
  have hprod_nn := Int.mul_nonneg (sq_nonneg_int (a₀ * y₁ - a₁ * y₀)) hfac_nn
  refine ⟨hid, by omega, ?_⟩
  intro ha1p hy1p hylt
  have hy3_pos : 0 < y₀ ^ 3 - y₁ ^ 3 := by
    have hf : y₀ ^ 3 - y₁ ^ 3 = (y₀ - y₁) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by grind
    rw [hf]
    have hy1sq : 0 < y₁ ^ 2 := by
      have hsq : y₁ ^ 2 = y₁ * y₁ := by grind
      rw [hsq]
      exact Int.mul_pos hy1p hy1p
    exact Int.mul_pos (by omega) (by have := sq_nonneg_int y₀; have := Int.mul_nonneg (by omega : 0 ≤ y₀) hy1; omega)
  have hfac_pos : 0 < a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := by
    have t1 : 0 < a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_pos (Int.mul_pos (by omega) hy1p) hy3_pos
    have t2 : 0 ≤ a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_nonneg (Int.mul_nonneg ha1 (by omega)) hy3_nn
    have t3 : 0 ≤ y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := Int.mul_nonneg (Int.mul_nonneg (by omega) hy1) hay2_nn
    omega
  constructor
  · intro heq
    have hz : (a₀ * y₁ - a₁ * y₀) ^ 2 *
        (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) = 0 := by
      omega
    have hsq0 : (a₀ * y₁ - a₁ * y₀) ^ 2 = 0 := by
      by_cases h0 : (a₀ * y₁ - a₁ * y₀) ^ 2 = 0
      · exact h0
      · have hp : 0 < (a₀ * y₁ - a₁ * y₀) ^ 2 := by have := sq_nonneg_int (a₀ * y₁ - a₁ * y₀); omega
        have := Int.mul_pos hp hfac_pos; omega
    have e := sq_eq_zero_int hsq0
    omega
  · intro hprop
    have hz : a₀ * y₁ - a₁ * y₀ = 0 := by omega
    rw [hz] at hid; grind

-- ============================================================================
-- SECTION 5: Rado & Popoviciu Incremental AM-GM Towers (Theorems 18-21)
-- ============================================================================

/-- **Theorem 18** (`rado_incremental_amgm_n3_sos`):
    Exact Rado (1935) `n = 3` additive incremental AM-GM tower identity (`3*(A₃ - G₃) ≥ 2*(A₂ - G₂)`
    with `a = x^6`, `b = y^6`, `c = z^6`, `G₂ = x^3*y^3`, `G₃ = x^2*y^2*z^2`):
    `z^6 + 2*x^3*y^3 - 3*x^2*y^2*z^2 = (z^2 - x*y)^2 * (z^2 + 2*x*y) ≥ 0`,
    with exact biconditional equality iff `z^2 = x*y` for `x, y, z > 0`. -/
theorem rado_incremental_amgm_n3_sos (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    z ^ 6 + 2 * x ^ 3 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z ^ 2 = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) ∧
    3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ z ^ 6 + 2 * x ^ 3 * y ^ 3 ∧
    (z ^ 6 + 2 * x ^ 3 * y ^ 3 = 3 * x ^ 2 * y ^ 2 * z ^ 2 ↔ z ^ 2 = x * y) := by
  have hid : z ^ 6 + 2 * x ^ 3 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z ^ 2
      = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) := by grind
  have hxy : 0 < x * y := Int.mul_pos hx hy
  have hz2 : 0 < z ^ 2 := by
    have hsq : z ^ 2 = z * z := by grind
    rw [hsq]
    exact Int.mul_pos hz hz
  have hfac : 0 < z ^ 2 + 2 * x * y := by
    have h2 : 2 * x * y = 2 * (x * y) := by grind
    omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (z ^ 2 - x * y)) (by omega : 0 ≤ z ^ 2 + 2 * x * y)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (z ^ 2 - x * y) ^ 2 = 0 := by
      by_cases h0 : (z ^ 2 - x * y) ^ 2 = 0
      · exact h0
      · have hp : 0 < (z ^ 2 - x * y) ^ 2 := by have := sq_nonneg_int (z ^ 2 - x * y); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq; rw [heq] at hid; grind

/-- **Theorem 19** (`rado_incremental_amgm_n4_sos`):
    Exact Rado (1935) `n = 4` additive incremental AM-GM tower identity (`4*(A₄ - G₄) ≥ 3*(A₃ - G₃)`
    with `d = W^4`, `G₃ = T^4`, `G₄ = T^3*W`):
    `W^4 + 3*T^4 - 4*T^3*W = (W - T)^2 * (W^2 + 2*W*T + 3*T^2) ≥ 0`,
    with exact biconditional equality iff `W = T` for `W, T > 0`. -/
theorem rado_incremental_amgm_n4_sos (W T : Int) (hW : 0 < W) (hT : 0 < T) :
    W ^ 4 + 3 * T ^ 4 - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) ∧
    4 * T ^ 3 * W ≤ W ^ 4 + 3 * T ^ 4 ∧
    (W ^ 4 + 3 * T ^ 4 = 4 * T ^ 3 * W ↔ W = T) := by
  have hid : W ^ 4 + 3 * T ^ 4 - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) := by grind
  have hWT : 0 < W * T := Int.mul_pos hW hT
  have hfac : 0 < W ^ 2 + 2 * W * T + 3 * T ^ 2 := by
    have h2 : 2 * W * T = 2 * (W * T) := by grind
    have := sq_nonneg_int W; have := sq_nonneg_int T; omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (W - T)) (by omega : 0 ≤ W ^ 2 + 2 * W * T + 3 * T ^ 2)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (W - T) ^ 2 = 0 := by
      by_cases h0 : (W - T) ^ 2 = 0
      · exact h0
      · have hp : 0 < (W - T) ^ 2 := by have := sq_nonneg_int (W - T); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq; subst heq; grind

/-- **Theorem 20** (`popoviciu_incremental_amgm_n3_sos`):
    Exact Popoviciu `n = 3` multiplicative incremental AM-GM tower identity
    (`(A₃/G₃)^3 ≥ (A₂/G₂)^2`, cleared by `108*a*b*c`):
    `4*(a + b + c)^3 - 27*(a + b)^2*c = (a + b - 2*c)^2 * (4*a + 4*b + c) ≥ 0`,
    with exact biconditional equality iff `a + b = 2*c` for `a, b, c > 0`. -/
theorem popoviciu_incremental_amgm_n3_sos (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) ∧
    27 * (a + b) ^ 2 * c ≤ 4 * (a + b + c) ^ 3 ∧
    (4 * (a + b + c) ^ 3 = 27 * (a + b) ^ 2 * c ↔ a + b = 2 * c) := by
  have hid : 4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) := by grind
  have hfac : 0 < 4 * a + 4 * b + c := by omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (a + b - 2 * c)) (by omega : 0 ≤ 4 * a + 4 * b + c)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (a + b - 2 * c) ^ 2 = 0 := by
      by_cases h0 : (a + b - 2 * c) ^ 2 = 0
      · exact h0
      · have hp : 0 < (a + b - 2 * c) ^ 2 := by have := sq_nonneg_int (a + b - 2 * c); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq
    have hz : a + b - 2 * c = 0 := by omega
    rw [hz] at hid; grind

/-- **Theorem 21** (`popoviciu_incremental_amgm_n4_sos`):
    Exact Popoviciu (1956) `n = 4` multiplicative incremental AM-GM tower identity
    (`(A₄/G₄)^4 ≥ (A₃/G₃)^3`, writing `S = a + b + c`):
    `27*(S + d)^4 - 256*S^3*d = (S - 3*d)^2 * (27*S^2 + 14*S*d + 3*d^2) ≥ 0`,
    with exact biconditional equality iff `S = 3*d` for `S, d > 0`. -/
theorem popoviciu_incremental_amgm_n4_sos (S d : Int) (hS : 0 < S) (hd : 0 < d) :
    27 * (S + d) ^ 4 - 256 * S ^ 3 * d = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) ∧
    256 * S ^ 3 * d ≤ 27 * (S + d) ^ 4 ∧
    (27 * (S + d) ^ 4 = 256 * S ^ 3 * d ↔ S = 3 * d) := by
  have hid : 27 * (S + d) ^ 4 - 256 * S ^ 3 * d
      = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) := by grind
  have hSd : 0 < S * d := Int.mul_pos hS hd
  have hfac : 0 < 27 * S ^ 2 + 14 * S * d + 3 * d ^ 2 := by
    have h14 : 14 * S * d = 14 * (S * d) := by grind
    have := sq_nonneg_int S; have := sq_nonneg_int d; omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (S - 3 * d)) (by omega : 0 ≤ 27 * S ^ 2 + 14 * S * d + 3 * d ^ 2)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (S - 3 * d) ^ 2 = 0 := by
      by_cases h0 : (S - 3 * d) ^ 2 = 0
      · exact h0
      · have hp : 0 < (S - 3 * d) ^ 2 := by have := sq_nonneg_int (S - 3 * d); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq
    have hz : S - 3 * d = 0 := by omega
    rw [hz] at hid; grind

-- ============================================================================
-- SECTION 6: Vasc-Schur Quartic Cyclic Cones, Motzkin Hilbert-17 Multiplier,
-- and Choi-Lam / Cyclic Laplacian Cones (Theorems 22-26)
-- ============================================================================

/-- **Theorem 22** (`vasc_quartic_cyclic_three_square_sos`):
    Exact 3-square cyclic SOS identity for Vasc's (Cirtoaje 2006) quartic inequality,
    valid for ALL integers (and reals) `a, b, c` without sign restrictions:
    `2*((a^2 + b^2 + c^2)^2 - 3*(a^3*b + b^3*c + c^3*a))
     = (a^2 - b^2 - a*b + 2*b*c - c*a)^2
       + (b^2 - c^2 - b*c + 2*c*a - a*b)^2
       + (c^2 - a^2 - c*a + 2*a*b - b*c)^2 ≥ 0`. -/
theorem vasc_quartic_cyclic_three_square_sos (a b c : Int) :
    2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 ∧
    3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  have hid : 2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 := by grind
  have h1 := sq_nonneg_int (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a)
  have h2 := sq_nonneg_int (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b)
  have h3 := sq_nonneg_int (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c)
  exact ⟨hid, by omega⟩

/-- **Theorem 23** (`vasc_heptagon_non_equilateral_root_zero`):
    Exact algebraic factorization along the heptagon rational curve
    `(a, b, c) = (t^2 + t + 1, 4 - t^2, 2 - t)`:
    `(a^2 + b^2 + c^2)^2 - 3*(a^3*b + b^3*c + c^3*a) = 7 * (t^2 + 3) * (t^3 + t^2 - 2*t - 1)^2 ≥ 0`,
    proving exact vanishing at all three non-equilateral roots `t = 2*cos(2kπ/7)` (`k = 1, 2, 3`)
    of the heptagon minimal polynomial `P₇(t) = t^3 + t^2 - 2*t - 1`. -/
theorem vasc_heptagon_non_equilateral_root_zero (t : Int) :
    let a := t ^ 2 + t + 1;
    let b := 4 - t ^ 2;
    let c := 2 - t;
    let p7 := t ^ 3 + t ^ 2 - 2 * t - 1;
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a)
      = 7 * (t ^ 2 + 3) * p7 ^ 2 ∧
    a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a = (t + 5) * p7 ∧
    b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b = (2 * t - 4) * p7 ∧
    c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c = (-3 * t - 1) * p7 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 24** (`schur_degree_four_global_two_square_sos`):
    Exact global 2-square SOS identity for degree-4 Schur's polynomial valid over ALL of `Z`
    (and `R`, including arbitrary negative arguments):
    `4*(x^2*(x-y)*(x-z) + y^2*(y-z)*(y-x) + z^2*(z-x)*(z-y))
     = (2*x^2 - y^2 - z^2 - x*y - x*z + 2*y*z)^2 + 3*(y - z)^2*(x - y - z)^2 ≥ 0`. -/
theorem schur_degree_four_global_two_square_sos (x y z : Int) :
    4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 ∧
    0 ≤ x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y) := by
  have hid : 4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 := by grind
  have h1 := sq_nonneg_int (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z)
  have h2 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (sq_nonneg_int (y - z)))
      (sq_nonneg_int (x - y - z))
  exact ⟨hid, by omega⟩

/-- **Theorem 25** (`motzkin_hilbert17_three_square_multiplier_sos`):
    Exact Artin-Hilbert-17 3-square rational SOS certificate for Motzkin's (1967) non-SOS
    positive semidefinite polynomial `M(x, y) = x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1`:
    (i) `(x^2 + y^2) * M(x, y) = x^2*y^2*(x^2 + y^2 - 2)^2 + (x^2*y - y)^2 + (x*y^2 - x)^2 ≥ 0`;
    (ii) Global nonnegativity `0 ≤ M(x, y)` for ALL `x, y : Int`;
    (iii) Exact zero characterization: `M(x, y) = 0 ↔ x^2 = 1 ∧ y^2 = 1` (the four corners `(±1, ±1)`). -/
theorem motzkin_hilbert17_three_square_multiplier_sos (x y : Int) :
    let M := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1;
    (x ^ 2 + y ^ 2) * M = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 ∧
    0 ≤ M ∧
    (M = 0 ↔ x ^ 2 = 1 ∧ y ^ 2 = 1) := by
  dsimp only
  have hid : (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1)
      = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 := by grind
  have hx2 := sq_nonneg_int x
  have hy2 := sq_nonneg_int y
  have hs1 : 0 ≤ x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg hx2 hy2) (sq_nonneg_int _)
  have hs2 := sq_nonneg_int (x ^ 2 * y - y)
  have hs3 := sq_nonneg_int (x * y ^ 2 - x)
  have hM_nn : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
    by_cases hxy0 : x ^ 2 + y ^ 2 = 0
    · have ex := sq_eq_zero_int (by omega : x ^ 2 = 0)
      have ey := sq_eq_zero_int (by omega : y ^ 2 = 0)
      subst ex; subst ey; omega
    · have hpos : 0 < x ^ 2 + y ^ 2 := by omega
      by_cases hge : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1
      · exact hge
      · have hlt : 0 < -(x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) := by omega
        have hmul := Int.mul_pos hpos hlt
        have hflip : (x ^ 2 + y ^ 2) * (-(x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1))
            = -((x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1)) := by grind
        omega
  refine ⟨hid, hM_nn, ?_⟩
  constructor
  · intro hM0
    have hsum0 : x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 = 0 := by
      rw [← hid, hM0]; omega
    have e2 := sq_eq_zero_int (by omega : (x ^ 2 * y - y) ^ 2 = 0)
    have e3 := sq_eq_zero_int (by omega : (x * y ^ 2 - x) ^ 2 = 0)
    have hx_ne : x ≠ 0 := by
      intro hx0; subst hx0; simp at hM0
    have hy_ne : y ≠ 0 := by
      intro hy0; subst hy0; simp at hM0
    have hf2 : (x ^ 2 - 1) * y = 0 := by grind
    have hf3 : (y ^ 2 - 1) * x = 0 := by grind
    have hx1 : x ^ 2 - 1 = 0 := by
      by_cases h : x ^ 2 - 1 = 0
      · exact h
      · exact absurd hf2 (Int.mul_ne_zero h hy_ne)
    have hy1 : y ^ 2 - 1 = 0 := by
      by_cases h : y ^ 2 - 1 = 0
      · exact h
      · exact absurd hf3 (Int.mul_ne_zero h hx_ne)
    omega
  · rintro ⟨hx1, hy1⟩
    have h4x : x ^ 4 = (x ^ 2) ^ 2 := by grind
    have h4y : y ^ 4 = (y ^ 2) ^ 2 := by grind
    rw [h4x, h4y, hx1, hy1]; decide

/-- **Theorem 26** (`choi_lam_and_all_N_cyclic_laplacian_cone`):
    (i) Exact ternary cubic AM-GM SOS identity `2*(a^3 + b^3 + c^3 - 3*a*b*c) = (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)`
        and Choi-Lam (1977) ternary sextic inequality `3*x^2*y^2*z^2 ≤ x^4*y^2 + y^4*z^2 + z^4*x^2`
        valid over ALL of `Z` (proved via the degree-18 cubic AM-GM SOS certificate
        `2*((U+V+W)^3 - 27*U*V*W) = (U+V+W)*((U-V)^2+(V-W)^2+(W-U)^2) + 6*(W*(U-V)^2+U*(V-W)^2+V*(W-U)^2) ≥ 0`
        on `U = x^4*y^2`, `V = y^4*z^2`, `W = z^4*x^2` with `27*U*V*W = (3*x^2*y^2*z^2)^3` and monotonicity of `t ↦ t^3`);
    (ii) Universal all-`N` cyclic Laplacian quadratic-form identity for length `N + 1`:
         `∑_{i=1}^{N+1} (u_i - u_{nxt(i)})^2 = 2*∑_{i=1}^{N+1} u_i^2 - 2*∑_{i=1}^{N+1} u_i*u_{nxt(i)} ≥ 0`. -/
theorem choi_lam_and_all_N_cyclic_laplacian_cone (a b c x y z : Int) (u : Nat → Int) (N : Nat) :
    2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c)
      = (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ∧
    (0 ≤ a + b + c → 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3) ∧
    3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 ∧
    (let nxt : Nat → Nat := fun i => if i = N + 1 then 1 else i + 1;
     sum1 (fun i => (u i - u (nxt i)) ^ 2) (N + 1)
       = 2 * sum1 (fun i => u i ^ 2) (N + 1) - 2 * sum1 (fun i => u i * u (nxt i)) (N + 1) ∧
     sum1 (fun i => u i * u (nxt i)) (N + 1) ≤ sum1 (fun i => u i ^ 2) (N + 1)) := by
  have hcub : ∀ p q r : Int,
      2 * (p ^ 3 + q ^ 3 + r ^ 3 - 3 * p * q * r)
        = (p + q + r) * ((p - q) ^ 2 + (q - r) ^ 2 + (r - p) ^ 2) := by
    intro p q r; grind
  have hcl : 3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 := by
    -- Exact cubic AM-GM on U = x^4*y^2, V = y^4*z^2, W = z^4*x^2:
    -- 2*((U+V+W)^3 - 27*U*V*W) = (U+V+W)*sum(U-V)^2 + 6*sum W*(U-V)^2 >= 0, and U*V*W = (x^2*y^2*z^2)^3!
    let U := x ^ 4 * y ^ 2
    let V := y ^ 4 * z ^ 2
    let W := z ^ 4 * x ^ 2
    let P := x ^ 2 * y ^ 2 * z ^ 2
    have hU : 0 ≤ U := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by grind
      exact Int.mul_nonneg (by rw [this]; exact sq_nonneg_int _) (sq_nonneg_int _)
    have hV : 0 ≤ V := by
      have : y ^ 4 = (y ^ 2) ^ 2 := by grind
      exact Int.mul_nonneg (by rw [this]; exact sq_nonneg_int _) (sq_nonneg_int _)
    have hW : 0 ≤ W := by
      have : z ^ 4 = (z ^ 2) ^ 2 := by grind
      exact Int.mul_nonneg (by rw [this]; exact sq_nonneg_int _) (sq_nonneg_int _)
    have hP : 0 ≤ P := Int.mul_nonneg (Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)) (sq_nonneg_int _)
    have hamgm : 2 * ((U + V + W) ^ 3 - 27 * U * V * W)
        = (U + V + W) * ((U - V) ^ 2 + (V - W) ^ 2 + (W - U) ^ 2)
          + 6 * (W * (U - V) ^ 2 + U * (V - W) ^ 2 + V * (W - U) ^ 2) := by grind
    have hprod : 27 * U * V * W = (3 * P) ^ 3 := by grind
    have hnn1 : 0 ≤ (U + V + W) * ((U - V) ^ 2 + (V - W) ^ 2 + (W - U) ^ 2) :=
      Int.mul_nonneg (by omega) (by have := sq_nonneg_int (U - V); have := sq_nonneg_int (V - W); have := sq_nonneg_int (W - U); omega)
    have hnn2 : 0 ≤ 6 * (W * (U - V) ^ 2 + U * (V - W) ^ 2 + V * (W - U) ^ 2) :=
      Int.mul_nonneg (by omega)
        (by have := Int.mul_nonneg hW (sq_nonneg_int (U - V))
            have := Int.mul_nonneg hU (sq_nonneg_int (V - W))
            have := Int.mul_nonneg hV (sq_nonneg_int (W - U)); omega)
    have hcube_le : (3 * P) ^ 3 ≤ (U + V + W) ^ 3 := by omega
    by_cases hle : 3 * P ≤ U + V + W
    · dsimp only [U, V, W, P] at hle
      have h3 : 3 * (x ^ 2 * y ^ 2 * z ^ 2) = 3 * x ^ 2 * y ^ 2 * z ^ 2 := by grind
      omega
    · have hdiff : 0 < 3 * P - (U + V + W) := by omega
      have hfac : (3 * P) ^ 3 - (U + V + W) ^ 3
          = (3 * P - (U + V + W)) * ((3 * P) ^ 2 + (3 * P) * (U + V + W) + (U + V + W) ^ 2) := by grind
      have hquad : 0 < (3 * P) ^ 2 + (3 * P) * (U + V + W) + (U + V + W) ^ 2 := by
        have hp3 : 0 < 3 * P := by omega
        have hsq : 0 < (3 * P) ^ 2 := by
          have heq : (3 * P) ^ 2 = (3 * P) * (3 * P) := by grind
          rw [heq]
          exact Int.mul_pos hp3 hp3
        have hm := Int.mul_nonneg (by omega : 0 ≤ 3 * P) (by omega : 0 ≤ U + V + W)
        have hsq2 := sq_nonneg_int (U + V + W)
        omega
      have hgt := Int.mul_pos hdiff hquad
      omega
  refine ⟨hcub a b c, ?_, hcl, ?_⟩
  · intro hsum
    have h := hcub a b c
    have hsq : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
      have := sq_nonneg_int (a - b); have := sq_nonneg_int (b - c); have := sq_nonneg_int (c - a); omega
    have hnn := Int.mul_nonneg hsum hsq
    omega
  · dsimp only
    let nxt : Nat → Nat := fun i => if i = N + 1 then 1 else i + 1
    have hexp : ∀ m : Nat,
        sum1 (fun i => (u i - u (nxt i)) ^ 2) m
          = sum1 (fun i => u i ^ 2) m + sum1 (fun i => u (nxt i) ^ 2) m - 2 * sum1 (fun i => u i * u (nxt i)) m := by
      intro m
      induction m with
      | zero => simp [sum1]
      | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
    -- Cyclic shift preserves sum of squares over 1..(N+1)
    have hshift : sum1 (fun i => u (nxt i) ^ 2) (N + 1) = sum1 (fun i => u i ^ 2) (N + 1) := by
      have hpref : ∀ k : Nat, k ≤ N →
          sum1 (fun i => u (nxt i) ^ 2) k = sum1 (fun i => u (i + 1) ^ 2) k := by
        intro k hk
        apply sum1_congr k
        intro i hi1 hik
        have hne : i ≠ N + 1 := by omega
        simp [nxt, hne]
      have hshift_raw : ∀ k : Nat,
          sum1 (fun i => u (i + 1) ^ 2) k + u 1 ^ 2 = sum1 (fun i => u i ^ 2) (k + 1) := by
        intro k
        induction k with
        | zero => simp [sum1]
        | succ r ihr => rw [sum1, sum1, ← ihr]; omega
      rw [sum1, hpref N (by omega)]
      have hlast : nxt (N + 1) = 1 := by simp [nxt]
      rw [hlast]
      exact hshift_raw N
    have hlap : sum1 (fun i => (u i - u (nxt i)) ^ 2) (N + 1)
        = 2 * sum1 (fun i => u i ^ 2) (N + 1) - 2 * sum1 (fun i => u i * u (nxt i)) (N + 1) := by
      rw [hexp (N + 1), hshift]; omega
    have hnn : 0 ≤ sum1 (fun i => (u i - u (nxt i)) ^ 2) (N + 1) :=
      sum1_nonneg (N + 1) (fun k _ _ => sq_nonneg_int _)
    dsimp only [nxt] at hlap hnn
    exact ⟨hlap, by omega⟩

end ShapiroKaramataAczelVascGeometry
