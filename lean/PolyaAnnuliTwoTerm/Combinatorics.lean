/-
  PolyaAnnuliTwoTerm/Combinatorics.lean

  Standalone zero-Mathlib Lean 4 (v4.36.0) formalization of the combinatorial
  core of the angular lifting lemma (all dimensions d >= 3):
    1. Binomial coefficients and hockey-stick summation identity.
    2. Spherical-harmonic multiplicity decomposition:
         kappa(d, l) = c(d, l) + 2 * sum_{m < l} c(d, m).
    3. Exact finite Fubini rearrangement for radial counting sums.
    4. Exact paired AM-GM lattice bound 4*(m + k)*(m + p - k) <= (2*m + p)^2.
-/

namespace PolyaAnnuliTwoTerm

/-- Standard binomial coefficient C(n, k). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (by omega)]

/-- Finite sum `sum_{i = 0}^{n - 1} f i`. -/
def finSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => finSum n f + f n

theorem finSum_zero (f : Nat → Nat) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Nat → Nat) :
    finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem finSum_add (n : Nat) (f g : Nat → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    omega

theorem finSum_mul_left (n c : Nat) (f : Nat → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, Nat.mul_add]

theorem finSum_mul_right (n c : Nat) (f : Nat → Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, Nat.add_mul]

/-- Exact hockey-stick identity:
    `sum_{m = 0}^{l - 1} binom (m + p) p = binom (l + p) (p + 1)`
    valid for all `p, l : Nat` (for `l = 0`, LHS = 0 and RHS = `binom p (p+1) = 0`). -/
theorem hockey_stick (p l : Nat) :
    finSum l (fun m => binom (m + p) p) = binom (l + p) (p + 1) := by
  induction l with
  | zero =>
    simp [finSum, binom_eq_zero_of_lt (Nat.lt_succ_self p)]
  | succ l ih =>
    rw [finSum_succ, ih]
    have h1 : l + 1 + p = (l + p) + 1 := by omega
    rw [h1, binom_succ_succ]
    omega

/-- Generating-function coefficient `c_m = binom (m + p - 1) (p - 1)` for `p = d - 2 >= 1`,
    parameterized by `q = p - 1 = d - 3 >= 0`. -/
def liftCoeff (q m : Nat) : Nat := binom (m + q) q

/-- Spherical harmonic multiplicity on S^{d-1} (`d = q + 3 >= 3`) for angular degree `l`:
    `kappa(q + 3, l) = binom (l + q + 1) (q + 1) + binom (l + q) (q + 1)` for `l >= 1`,
    and `kappa(q + 3, 0) = 1`. Equivalently `binom (l + q + 1) (q + 1) + binom (l + q) (q + 1)`
    for ALL `l : Nat` (since at `l = 0`, `binom (q+1) (q+1) + binom q (q+1) = 1 + 0 = 1`). -/
def sphHarmMult (q l : Nat) : Nat :=
  binom (l + q + 1) (q + 1) + binom (l + q) (q + 1)

/-- Exact angular-lifting multiplicity decomposition for ALL dimensions `d = q + 3 >= 3`
    and ALL angular degrees `l >= 0`:
      `sphHarmMult q l = liftCoeff q l + 2 * sum_{m < l} liftCoeff q m`. -/
theorem sphHarmMult_decomp (q l : Nat) :
    sphHarmMult q l = liftCoeff q l + 2 * finSum l (fun m => liftCoeff q m) := by
  unfold sphHarmMult liftCoeff
  rw [hockey_stick q l]
  have hstep : binom (l + q + 1) (q + 1) = binom (l + q) q + binom (l + q) (q + 1) := rfl
  rw [hstep]
  omega

/-- Exact lower-triangular double-sum swap:
    `sum_{l = 0}^{N - 1} (sum_{m = 0}^{l - 1} a m) * b l = sum_{m = 0}^{N - 1} a m * (sum_{j = 0}^{N - 1 - m - 1} b (m + 1 + j))`. -/
theorem finSum_triangular_swap (N : Nat) (a b : Nat → Nat) :
    finSum N (fun l => finSum l a * b l) =
    finSum N (fun m => a m * finSum (N - 1 - m) (fun j => b (m + 1 + j))) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [finSum_succ, ih]
    rw [finSum_succ]
    have hzero : N + 1 - 1 - N = 0 := by omega
    rw [hzero, finSum_zero, Nat.mul_zero, Nat.add_zero]
    have hsplit :
        finSum N (fun m => a m * finSum (N + 1 - 1 - m) (fun j => b (m + 1 + j))) =
        finSum N (fun m => a m * finSum (N - 1 - m) (fun j => b (m + 1 + j)) + a m * b N) := by
      apply finSum_congr
      intro m hm
      have hlen : N + 1 - 1 - m = (N - 1 - m) + 1 := by omega
      rw [hlen, finSum_succ, Nat.mul_add]
      have hidx : m + 1 + (N - 1 - m) = N := by omega
      rw [hidx]
    rw [hsplit, finSum_add, finSum_mul_right]

/-- Exact finite Fubini lifting identity for ALL dimensions `d = q + 3 >= 3`:
    `sum_{l < N} kappa(d, l) * f l = sum_{m < N} c_m * (f m + 2 * sum_{j = 1}^{N - 1 - m} f (m + j))`. -/
theorem angular_lifting_fubini (q N : Nat) (f : Nat → Nat) :
    finSum N (fun l => sphHarmMult q l * f l) =
    finSum N (fun m =>
      liftCoeff q m * (f m + 2 * finSum (N - 1 - m) (fun j => f (m + 1 + j)))) := by
  have h1 : finSum N (fun l => sphHarmMult q l * f l) =
      finSum N (fun l => liftCoeff q l * f l + 2 * (finSum l (fun m => liftCoeff q m) * f l)) := by
    apply finSum_congr
    intro l _
    rw [sphHarmMult_decomp q l, Nat.add_mul, Nat.mul_assoc]
  rw [h1, finSum_add, finSum_mul_left, finSum_triangular_swap]
  have h2 :
      2 * finSum N (fun m => liftCoeff q m * finSum (N - 1 - m) (fun j => f (m + 1 + j))) =
      finSum N (fun m => liftCoeff q m * (2 * finSum (N - 1 - m) (fun j => f (m + 1 + j)))) := by
    rw [← finSum_mul_left]
    apply finSum_congr
    intro m _
    rw [Nat.mul_left_comm]
  rw [h2, ← finSum_add]
  apply finSum_congr
  intro m _
  rw [Nat.mul_add]

/-- Exact paired AM-GM kernel inequality at lattice points:
    for all `m, p, k : Nat` with `k <= p`,
      `4 * (m + k) * (m + p - k) <= (2 * m + p)^2`,
    which pairs symmetric factors in `prod_{i=0}^p (m + i)` around their midpoint `m + p/2`. -/
theorem paired_am_gm_nat (m p k : Nat) (hk : k ≤ p) :
    4 * (m + k) * (m + (p - k)) ≤ (2 * m + p) * (2 * m + p) := by
  have h : (2 * m + p) * (2 * m + p) =
      4 * (m + k) * (m + (p - k)) + (p - 2 * k) * (p - 2 * k) ∨
      (2 * m + p) * (2 * m + p) =
      4 * (m + k) * (m + (p - k)) + (2 * k - p) * (2 * k - p) := by
    by_cases hkp : 2 * k ≤ p
    · left
      have hpk : p - k = (p - 2 * k) + k := by omega
      have hp : p = (p - 2 * k) + 2 * k := by omega
      generalize hdef : p - 2 * k = d at hpk hp ⊢
      rw [hpk, hp]
      grind
    · right
      have hk_eq : k = (2 * k - p) + (p - k) := by omega
      have hp_eq : p = (p - k) + k := by omega
      generalize hdef : 2 * k - p = d at hk_eq ⊢
      rw [hp_eq, hk_eq]
      grind
  rcases h with h | h <;> omega

end PolyaAnnuliTwoTerm
