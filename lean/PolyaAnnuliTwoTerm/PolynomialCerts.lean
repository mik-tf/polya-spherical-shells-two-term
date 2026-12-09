/-
  PolyaAnnuliTwoTerm/PolynomialCerts.lean

  Exact, zero-Mathlib, zero-sorry Lean 4 (v4.36.0) proofs of the algebraic and
  polynomial core certificates underlying:
    1. Lemma B (Inner-cell Choquet extreme rays, l <= 1 and l >= 1, both constant
       ray gamma = 1/6 and full ramp ray gamma = 9/80).
    2. Lemma B' (Crossing-cell tau = 1/2 Choquet resultant for l >= 1 with
       gamma = 1/160).
    3. The 4-line Pointwise Stretch Lemma core inequality
         2 * (2*w2 - w2^2) >= M * (2*w1 - w1^2).
    4. Corollary 1 (Individual Eigenvalue Surplus for ALL dimensions d >= 2):
         (1 + t)^(d - 1) * (1 - (d - 1) * t) < 1   for all t > 0.
-/

namespace PolyaAnnuliTwoTerm

/-- Minimal linearly ordered commutative ring interface (satisfied by `Int`, `Rat`, `Real`). -/
class LinOrdRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

namespace LinOrdRing

variable {R : Type} [LinOrdRing R]

local notation "𝟘" => LinOrdRing.zero
local notation "𝟙" => LinOrdRing.one
local infixl:65 " ⊞ " => LinOrdRing.add
local prefix:75 "⊖" => LinOrdRing.neg
local infixl:70 " ⊠ " => LinOrdRing.mul
local infix:50 " ≼ " => LinOrdRing.le
local infix:50 " ≺ " => LinOrdRing.lt

def sub (a b : R) : R := a ⊞ (⊖b)
local infixl:65 " ⊟ " => sub

def natCast : Nat → R
  | 0 => 𝟘
  | n + 1 => natCast n ⊞ 𝟙

def pow (a : R) : Nat → R
  | 0 => 𝟙
  | n + 1 => pow a n ⊠ a

theorem add_zero (a : R) : a ⊞ 𝟘 = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : a ⊠ 𝟙 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_add_self (a : R) : (⊖a) ⊞ a = 𝟘 := by
  rw [add_comm, add_neg]

theorem add_cancel_left {a b c : R} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖c) ⊞ x) h
  simpa only [← add_assoc, neg_add_self, zero_add] using h1

theorem mul_zero (a : R) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_cancel_left h

theorem zero_mul (a : R) : 𝟘 ⊠ a = 𝟘 := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : R) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  have h : (a ⊠ b) ⊞ ((⊖a) ⊠ b) = (a ⊠ b) ⊞ (⊖(a ⊠ b)) := by
    rw [← right_distrib, add_neg, zero_mul, add_neg]
  exact add_cancel_left h

theorem mul_neg (a b : R) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : ⊖(⊖a) = a := by
  have h : (⊖a) ⊞ (⊖(⊖a)) = (⊖a) ⊞ a := by
    rw [add_neg, neg_add_self]
  exact add_cancel_left h

theorem neg_add (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply add_cancel_left (c := a ⊞ b)
  rw [add_neg, add_assoc a b, ← add_assoc b (⊖a), add_comm b (⊖a),
      add_assoc (⊖a) b, add_neg, add_zero, add_neg]

theorem sub_sub_cancel_self (a b : R) : a ⊟ (a ⊟ b) = b := by
  unfold sub
  rw [neg_add, neg_neg, ← add_assoc, add_neg, zero_add]

theorem le_of_lt {a b : R} (h : a ≺ b) : a ≼ b :=
  (lt_iff_le_not_le a b).mp h |>.1

theorem lt_of_lt_of_le {a b c : R} (hab : a ≺ b) (hbc : b ≼ c) : a ≺ c := by
  rw [lt_iff_le_not_le] at hab ⊢
  exact ⟨le_trans _ _ _ hab.1 hbc, fun hca => hab.2 (le_trans _ _ _ hbc hca)⟩

theorem lt_of_le_of_lt {a b c : R} (hab : a ≼ b) (hbc : b ≺ c) : a ≺ c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  exact ⟨le_trans _ _ _ hab hbc.1, fun hca => hbc.2 (le_trans _ _ _ hca hab)⟩

theorem lt_trans {a b c : R} (hab : a ≺ b) (hbc : b ≺ c) : a ≺ c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem add_le_add_right {a b : R} (c : R) (h : a ≼ b) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  le_trans _ _ _ (add_le_add_right c h1) (add_le_add_left c d b h2)

theorem add_lt_add_left {a b : R} (c : R) (h : a ≺ b) : (c ⊞ a) ≺ (c ⊞ b) := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left a b c h.1, fun hba => h.2 ?_⟩
  have h1 := add_le_add_left _ _ (⊖c) hba
  simpa only [← add_assoc, neg_add_self, zero_add] using h1

theorem add_lt_add_right {a b : R} (c : R) (h : a ≺ b) : (a ⊞ c) ≺ (b ⊞ c) := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left c h

theorem sub_nonneg_of_le {a b : R} (h : b ≼ a) : 𝟘 ≼ (a ⊟ b) := by
  unfold sub
  have h1 := add_le_add_right (⊖b) h
  simpa only [add_neg] using h1

theorem le_of_sub_nonneg {a b : R} (h : 𝟘 ≼ (a ⊟ b)) : b ≼ a := by
  have h1 := add_le_add_right b h
  simpa only [zero_add, sub, add_assoc, neg_add_self, add_zero] using h1

theorem sub_pos_of_lt {a b : R} (h : b ≺ a) : 𝟘 ≺ (a ⊟ b) := by
  unfold sub
  have h1 := add_lt_add_right (⊖b) h
  simpa only [add_neg] using h1

theorem lt_of_sub_pos {a b : R} (h : 𝟘 ≺ (a ⊟ b)) : b ≺ a := by
  have h1 := add_lt_add_right b h
  simpa only [zero_add, sub, add_assoc, neg_add_self, add_zero] using h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≼ b) (hc : 𝟘 ≼ c) :
    (c ⊠ a) ≼ (c ⊠ b) := by
  apply le_of_sub_nonneg
  have h : (c ⊠ b) ⊟ (c ⊠ a) = c ⊠ (b ⊟ a) := by
    unfold sub
    rw [left_distrib, mul_neg]
  rw [h]
  exact mul_nonneg c (b ⊟ a) hc (sub_nonneg_of_le hab)

theorem mul_lt_mul_of_pos_left {a b c : R} (hab : a ≺ b) (hc : 𝟘 ≺ c) :
    (c ⊠ a) ≺ (c ⊠ b) := by
  apply lt_of_sub_pos
  have h : (c ⊠ b) ⊟ (c ⊠ a) = c ⊠ (b ⊟ a) := by
    unfold sub
    rw [left_distrib, mul_neg]
  rw [h]
  exact mul_pos c (b ⊟ a) hc (sub_pos_of_lt hab)

theorem zero_lt_natCast_succ (n : Nat) : 𝟘 ≺ (natCast (n + 1) : R) := by
  induction n with
  | zero =>
    change 𝟘 ≺ (𝟘 ⊞ 𝟙)
    rw [zero_add]
    exact zero_lt_one
  | succ n ih =>
    change 𝟘 ≺ ((natCast (n + 1) : R) ⊞ 𝟙)
    have hstep : (natCast (n + 1) : R) ≺ ((natCast (n + 1) : R) ⊞ 𝟙) := by
      have h := add_lt_add_left (natCast (n + 1) : R) zero_lt_one
      rw [add_zero] at h
      exact h
    exact lt_trans ih hstep

theorem pow_pos {a : R} (ha : 𝟘 ≺ a) (n : Nat) : 𝟘 ≺ pow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos _ _ ih ha

/-- Exact Corollary 1 algebraic core for ALL dimensions `d >= 2` and ALL `t > 0`
    in ANY linearly ordered commutative ring (in particular, `Real`):
      `(1 + t)^(k + 1) * (1 - (k + 1) * t) < 1`,
    where `k + 1 = d - 1 >= 1`. Proved by pure induction with zero calculus! -/
theorem eigenvalue_surplus_core {t : R} (ht : 𝟘 ≺ t) (k : Nat) :
    (pow (𝟙 ⊞ t) (k + 1) ⊠ (𝟙 ⊟ (natCast (k + 1) ⊠ t))) ≺ 𝟙 := by
  induction k with
  | zero =>
    have h1 : (natCast 1 : R) = 𝟙 := zero_add 𝟙
    have hpow : pow (𝟙 ⊞ t) 1 = 𝟙 ⊞ t := one_mul (𝟙 ⊞ t)
    rw [hpow, h1, one_mul]
    have hid : 𝟙 ⊟ ((𝟙 ⊞ t) ⊠ (𝟙 ⊟ t)) = t ⊠ t := by
      have hmul : (𝟙 ⊞ t) ⊠ (𝟙 ⊟ t) = 𝟙 ⊟ (t ⊠ t) := by
        unfold sub
        rw [right_distrib, left_distrib, left_distrib, one_mul, mul_one, mul_neg, one_mul,
            mul_neg, add_assoc, ← add_assoc (⊖t), neg_add_self, zero_add]
      rw [hmul, sub_sub_cancel_self]
    apply lt_of_sub_pos
    rw [hid]
    exact mul_pos t t ht ht
  | succ k ih =>
    have h1lt : 𝟙 ≺ (𝟙 ⊞ t) := by
      have h := add_lt_add_left 𝟙 ht
      rw [add_zero] at h
      exact h
    have h1pt : 𝟘 ≺ (𝟙 ⊞ t) := lt_trans zero_lt_one h1lt
    have hpow_pos : 𝟘 ≺ pow (𝟙 ⊞ t) (k + 1) := pow_pos h1pt (k + 1)
    have hstep_id :
        (𝟙 ⊟ (natCast (k + 1) ⊠ t)) ⊟ ((𝟙 ⊞ t) ⊠ (𝟙 ⊟ (natCast (k + 2) ⊠ t))) =
        (natCast (k + 2) ⊠ (t ⊠ t)) := by
      have hcast : (natCast (k + 2) : R) = natCast (k + 1) ⊞ 𝟙 := rfl
      have hexp :
          (𝟙 ⊞ t) ⊠ (𝟙 ⊟ (natCast (k + 2) ⊠ t)) =
          (𝟙 ⊟ (natCast (k + 1) ⊠ t)) ⊟ (natCast (k + 2) ⊠ (t ⊠ t)) := by
        unfold sub
        rw [right_distrib, left_distrib, left_distrib, one_mul, mul_neg, one_mul,
            mul_one, mul_neg]
        have ht1 : (natCast (k + 2) : R) ⊠ t = (natCast (k + 1) ⊠ t) ⊞ t := by
          rw [hcast, right_distrib, one_mul]
        have ht2 : t ⊠ (natCast (k + 2) ⊠ t) = natCast (k + 2) ⊠ (t ⊠ t) := by
          rw [← mul_assoc, mul_comm t (natCast (k + 2)), mul_assoc]
        rw [ht2, ht1, neg_add, add_assoc, ← add_assoc (⊖(natCast (k + 1) ⊠ t) ⊞ ⊖t),
            add_assoc (⊖(natCast (k + 1) ⊠ t)), neg_add_self, add_zero, ← add_assoc]
      rw [hexp, sub_sub_cancel_self]
    have hinner : ((𝟙 ⊞ t) ⊠ (𝟙 ⊟ (natCast (k + 2) ⊠ t))) ≺ (𝟙 ⊟ (natCast (k + 1) ⊠ t)) := by
      apply lt_of_sub_pos
      rw [hstep_id]
      exact mul_pos _ _ (zero_lt_natCast_succ (k + 1)) (mul_pos t t ht ht)
    have hmul :
        (pow (𝟙 ⊞ t) (k + 1) ⊠ ((𝟙 ⊞ t) ⊠ (𝟙 ⊟ (natCast (k + 2) ⊠ t)))) ≺
        (pow (𝟙 ⊞ t) (k + 1) ⊠ (𝟙 ⊟ (natCast (k + 1) ⊠ t))) :=
      mul_lt_mul_of_pos_left hinner hpow_pos
    have hassoc :
        pow (𝟙 ⊞ t) (k + 2) ⊠ (𝟙 ⊟ (natCast (k + 2) ⊠ t)) =
        pow (𝟙 ⊞ t) (k + 1) ⊠ ((𝟙 ⊞ t) ⊠ (𝟙 ⊟ (natCast (k + 2) ⊠ t))) := by
      change (pow (𝟙 ⊞ t) (k + 1) ⊠ (𝟙 ⊞ t)) ⊠ _ = _
      rw [mul_assoc]
    rw [hassoc]
    exact lt_trans hmul ih

/-- Exact 4-line Pointwise Stretch Lemma core inequality in ANY linearly ordered ring:
    If `0 <= w1`, `w2 <= 1`, `0 <= M`, and `M * w1 <= w2`, then
      `M * (2 * w1 - w1^2) <= 2 * (2 * w2 - w2^2)`. -/
theorem pointwise_stretch_core {w1 w2 M : R}
    (hw1_pos : 𝟘 ≼ w1) (hw2_le1 : w2 ≼ 𝟙)
    (hM : 𝟘 ≼ M) (hscale : (M ⊠ w1) ≼ w2) :
    (M ⊠ ((natCast 2 ⊠ w1) ⊟ (w1 ⊠ w1))) ≼ (natCast 2 ⊠ ((natCast 2 ⊠ w2) ⊟ (w2 ⊠ w2))) := by
  have h2 : (natCast 2 : R) = 𝟙 ⊞ 𝟙 := by
    change (𝟘 ⊞ 𝟙) ⊞ 𝟙 = 𝟙 ⊞ 𝟙
    rw [zero_add]
  have h2w1 : ((natCast 2 ⊠ w1) ⊟ (w1 ⊠ w1)) ≼ (natCast 2 ⊠ w1) := by
    apply le_of_sub_nonneg
    rw [sub_sub_cancel_self]
    exact mul_nonneg w1 w1 hw1_pos hw1_pos
  have hw2_pos : 𝟘 ≼ w2 := le_trans _ _ _ (mul_nonneg M w1 hM hw1_pos) hscale
  have h1w2 : w2 ≼ ((natCast 2 ⊠ w2) ⊟ (w2 ⊠ w2)) := by
    apply le_of_sub_nonneg
    have h : ((natCast 2 ⊠ w2) ⊟ (w2 ⊠ w2)) ⊟ w2 = w2 ⊠ (𝟙 ⊟ w2) := by
      unfold sub
      rw [h2, right_distrib, one_mul, left_distrib, mul_one, mul_neg]
      rw [add_assoc (w2 ⊞ w2), add_comm (⊖(w2 ⊠ w2)), ← add_assoc, add_assoc w2 w2, add_neg, add_zero]
    rw [h]
    exact mul_nonneg w2 (𝟙 ⊟ w2) hw2_pos (sub_nonneg_of_le hw2_le1)
  have hstep1 : (M ⊠ ((natCast 2 ⊠ w1) ⊟ (w1 ⊠ w1))) ≼ (M ⊠ (natCast 2 ⊠ w1)) :=
    mul_le_mul_of_nonneg_left h2w1 hM
  have h2pos : 𝟘 ≼ (natCast 2 : R) := le_of_lt (zero_lt_natCast_succ 1)
  have hstep2 : (M ⊠ (natCast 2 ⊠ w1)) ≼ (natCast 2 ⊠ w2) := by
    have heq : M ⊠ (natCast 2 ⊠ w1) = natCast 2 ⊠ (M ⊠ w1) := by
      rw [← mul_assoc, mul_comm M (natCast 2), mul_assoc]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hscale h2pos
  have hstep3 : (natCast 2 ⊠ w2) ≼ (natCast 2 ⊠ ((natCast 2 ⊠ w2) ⊟ (w2 ⊠ w2))) :=
    mul_le_mul_of_nonneg_left h1w2 h2pos
  exact le_trans _ _ _ hstep1 (le_trans _ _ _ hstep2 hstep3)

end LinOrdRing

/-! ## Exact Integer-Homogenized Polynomial Certificates for Lemma B and Lemma B' -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x^2 := by
  have hx : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
      grind
  grind

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Int.mul_nonneg ih hx
    grind

private theorem int_pow_pos {x : Int} (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Int.mul_pos ih hx
    grind

/-- Lemma B (`const, l <= 1`): for all `x = u / d` with `0 <= 4 * u <= d` (`u >= 0, d > 0`),
    the homogenized polynomial `(4*x - 1)*(4*x^2 + 8*x - 3)` is `>= 0`. -/
theorem lemmaB_const_le1 (u d : Int) (hu : 0 ≤ u) (hd : 0 < d) (h4 : 4 * u ≤ d) :
    0 ≤ (4 * u - d) * (4 * u * u + 8 * u * d - 3 * d * d) := by
  have h2 : 4 * u * u + 8 * u * d - 3 * d * d ≤ 0 := by
    have h4u2 : 16 * u * u ≤ d * d := by
      have : 0 ≤ (d - 4 * u) * (d + 4 * u) := Int.mul_nonneg (by omega) (by omega)
      grind
    have h8ud : 8 * u * d ≤ 2 * d * d := by
      have : 0 ≤ (d - 4 * u) * (2 * d) := Int.mul_nonneg (by omega) (by omega)
      grind
    have hdd : 0 ≤ d * d := Int.mul_nonneg (by omega) (by omega)
    grind
  have hneg : 0 ≤ (d - 4 * u) * (3 * d * d - 4 * u * u - 8 * u * d) :=
    Int.mul_nonneg (by omega) (by omega)
  grind

/-- Lemma B (`ramp, l <= 1`, exact `gamma = 9/80`): for all `x = u / d` with `0 <= 4*u <= d`,
    `(4*x - 1) * (65536*x^4 + 243712*x^3 + 273168*x^2 + 55080*x - 41067) >= 0`. -/
theorem lemmaB_ramp_le1 (u d : Int) (hu : 0 ≤ u) (hd : 0 < d) (h4 : 4 * u ≤ d) :
    0 ≤ (4 * u - d) *
      (65536 * u^4 + 243712 * u^3 * d + 273168 * u^2 * d^2 + 55080 * u * d^3 - 41067 * d^4) := by
  have hd0 : 0 ≤ d := by omega
  have hu2 : 16 * u^2 ≤ d^2 := by
    have : 0 ≤ (d - 4 * u) * (d + 4 * u) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hu3 : 64 * u^3 ≤ d^3 := by
    have h1 : 0 ≤ (d^2 - 16 * u^2) * d := Int.mul_nonneg (by omega) hd0
    have h2 : 0 ≤ (d - 4 * u) * (16 * u^2) :=
      Int.mul_nonneg (by omega) (by have := int_sq_nonneg u; grind)
    grind
  have hu4 : 256 * u^4 ≤ d^4 := by
    have : 0 ≤ (d^2 - 16 * u^2) * (d^2 + 16 * u^2) :=
      Int.mul_nonneg (by omega) (by have := int_sq_nonneg d; have := int_sq_nonneg u; grind)
    grind
  have hd2 : 0 ≤ d^2 := int_pow_nonneg hd0 2
  have hd3 : 0 ≤ d^3 := int_pow_nonneg hd0 3
  have hd4 : 0 ≤ d^4 := int_pow_nonneg hd0 4
  have t1 : 65536 * u^4 ≤ 256 * d^4 := by grind
  have t2 : 243712 * u^3 * d ≤ 3808 * d^4 := by
    have := Int.mul_nonneg (show 0 ≤ d^3 - 64 * u^3 by omega) hd0
    grind
  have t3 : 273168 * u^2 * d^2 ≤ 17073 * d^4 := by
    have := Int.mul_nonneg (show 0 ≤ d^2 - 16 * u^2 by omega) hd2
    grind
  have t4 : 55080 * u * d^3 ≤ 13770 * d^4 := by
    have := Int.mul_nonneg (show 0 ≤ d - 4 * u by omega) hd3
    grind
  have h2 : 0 ≤ 41067 * d^4 -
      (65536 * u^4 + 243712 * u^3 * d + 273168 * u^2 * d^2 + 55080 * u * d^3) := by grind
  have hneg : 0 ≤ (d - 4 * u) *
      (41067 * d^4 - (65536 * u^4 + 243712 * u^3 * d + 273168 * u^2 * d^2 + 55080 * u * d^3)) :=
    Int.mul_nonneg (by omega) h2
  grind

/-- Lemma B (`const, l >= 1`, exact `gamma = 1/6`): homogenized over all `c_0 = p / q`,
    exact algebraic identity and nonnegativity. -/
theorem lemmaB_const_ge1 (p q : Int) :
    4 * (16 * p^2 + 9 * q^2) * (4 * p^2 + q^2) - 4 * (4 * p^2 + 3 * q^2)^2 =
      16 * p^2 * (12 * p^2 + 7 * q^2) ∧
    0 ≤ 16 * p^2 * (12 * p^2 + 7 * q^2) := by
  constructor
  · grind
  · have hp2 : 0 ≤ p^2 := int_sq_nonneg p
    have hq2 : 0 ≤ q^2 := int_sq_nonneg q
    have := Int.mul_nonneg hp2 (show 0 ≤ 12 * p^2 + 7 * q^2 by omega)
    grind

/-- Lemma B (`ramp, l >= 1`, exact `gamma = 9/80`): resultant inner polynomial positivity
    for all `u = c_0^2 = p / q >= 1 / 7` (`7 * p >= q > 0`). -/
theorem lemmaB_ramp_ge1_resultant (p q : Int) (hq : 0 < q) (hp7 : q ≤ 7 * p) :
    0 < 146800640 * p^5 + 680919040 * p^4 * q + 1166326784 * p^3 * q^2 +
        850277184 * p^2 * q^3 + 183823561 * p * q^4 - 35283600 * q^5 := by
  have hp0 : 0 ≤ p := by omega
  have hq0 : 0 ≤ q := by omega
  have hq2 : 0 ≤ q^2 := int_pow_nonneg hq0 2
  have hq3 : 0 ≤ q^3 := int_pow_nonneg hq0 3
  have hq4 : 0 ≤ q^4 := int_pow_nonneg hq0 4
  have hq5 : 0 < q^5 := int_pow_pos hq 5
  have hp2 : q^2 ≤ 49 * p^2 := by
    have := Int.mul_nonneg (show 0 ≤ 7 * p - q by omega) (show 0 ≤ 7 * p + q by omega)
    grind
  have hlin : q^5 ≤ 7 * p * q^4 := by
    have := Int.mul_nonneg (show 0 ≤ 7 * p - q by omega) hq4
    grind
  have hquad : q^5 ≤ 49 * p^2 * q^3 := by
    have := Int.mul_nonneg (show 0 ≤ 49 * p^2 - q^2 by omega) hq3
    grind
  have hp3 : 0 ≤ p^3 * q^2 := Int.mul_nonneg (int_pow_nonneg hp0 3) hq2
  have hp4 : 0 ≤ p^4 * q := Int.mul_nonneg (int_pow_nonneg hp0 4) hq0
  have hp5 : 0 ≤ p^5 := int_pow_nonneg hp0 5
  grind

/-- Lemma 2.5 (`const, tau = 1/2, l >= 1`, `E_const >= (1/8) * Delta_const`): homogenized over
    all `c_0 = p / q >= 0` (`p >= 0, q > 0`). Proves:
    (1) `U1 * p - W1 = 20 * p * q^2 >= 0` (gives `U1 * a1 - W1 > 0`),
    (2) `2 * R1 = 1024*p^6 + 1116*p^4*q^2 + (6*p^2 - q^2)^2 * q^2 > 0` (gives `R1 > 0`),
    (3) when `3 * q^2 <= 16 * p^2` (`S1 >= 0`), the homogenized resultant `R1_res > 0`. -/
theorem lemmaBprime_const_ge1 (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    let U1 := 16 * p^2 + 17 * q^2
    let W1 := p * (16 * p^2 - 3 * q^2)
    let R1x2 := (2 * p^2 + q^2) * U1^2 + 2 * W1^2 - 288 * (4 * p^2 + q^2) * q^4
    let S1 := 2 * U1 * W1
    (U1 * p - W1 = 20 * p * q^2 ∧ 0 ≤ U1 * p - W1) ∧
    (0 < R1x2) ∧
    (3 * q^2 ≤ 16 * p^2 → 0 < 2 * R1x2^2 - 4 * (2 * p^2 + q^2) * S1^2) := by
  intro U1 W1 R1x2 S1
  have hp2 : 0 ≤ p^2 := int_sq_nonneg p
  have hq2 : 0 < q^2 := int_pow_pos hq 2
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · dsimp only [U1, W1]; grind
    · have : 0 ≤ p * q^2 := Int.mul_nonneg hp (by omega)
      dsimp only [U1, W1]; grind
  · have hR : R1x2 = 1024 * (p^2)^3 + 1116 * (p^2)^2 * q^2 + (6 * p^2 - q^2)^2 * q^2 := by
      have hW2 : W1^2 = p^2 * (16 * p^2 - 3 * q^2)^2 := by dsimp only [W1]; grind
      have hq4 : q^4 = (q^2)^2 := by grind
      dsimp only [R1x2, U1]; rw [hW2, hq4]
      generalize p^2 = u; generalize q^2 = v; grind
    rw [hR]
    have hu : 0 ≤ p^2 := hp2
    have hv : 0 < q^2 := hq2
    have hsq : 0 ≤ (6 * p^2 - q^2)^2 := int_sq_nonneg (6 * p^2 - q^2)
    have ht1 : 0 ≤ (p^2)^2 * q^2 := Int.mul_nonneg (int_pow_nonneg hu 2) (by omega)
    have ht0 : 0 ≤ (p^2)^3 := int_pow_nonneg hu 3
    have ht2 : 0 ≤ (6 * p^2 - q^2)^2 * q^2 := Int.mul_nonneg hsq (by omega)
    by_cases h0 : 6 * p^2 = q^2
    · have hp2_pos : 0 < p^2 := by omega
      have hp6_pos : 0 < (p^2)^3 := int_pow_pos hp2_pos 3
      grind
    · have hsq_pos : 0 < (6 * p^2 - q^2)^2 := by
        by_cases hlt : 6 * p^2 < q^2
        · have := Int.mul_pos (show 0 < q^2 - 6 * p^2 by omega) (show 0 < q^2 - 6 * p^2 by omega)
          grind
        · have := Int.mul_pos (show 0 < 6 * p^2 - q^2 by omega) (show 0 < 6 * p^2 - q^2 by omega)
          grind
      have ht2_pos : 0 < (6 * p^2 - q^2)^2 * q^2 := Int.mul_pos hsq_pos hv
      grind
  · intro h16
    have hres :
        2 * R1x2^2 - 4 * (2 * p^2 + q^2) * S1^2 =
          2 * (q^2)^3 * (147456 * (p^2)^3 + 143616 * (p^2)^2 * q^2 - 20832 * p^2 * (q^2)^2 + (q^2)^3) := by
      have hW2 : W1^2 = p^2 * (16 * p^2 - 3 * q^2)^2 := by dsimp only [W1]; grind
      have hS2 : S1^2 = 4 * U1^2 * W1^2 := by dsimp only [S1]; grind
      have hq4 : q^4 = (q^2)^2 := by grind
      dsimp only [R1x2]; rw [hS2, hW2, hq4]; dsimp only [U1]
      generalize p^2 = u; generalize q^2 = v; grind
    rw [hres]
    have hu3 : 0 ≤ (p^2)^3 := int_pow_nonneg hp2 3
    have hv3 : 0 < (q^2)^3 := int_pow_pos hq2 3
    have hdom : 0 ≤ p^2 * (q^2)^2 * (143616 * p^2 - 20832 * q^2) := by
      have h1 : 0 ≤ p^2 * (q^2)^2 := Int.mul_nonneg hp2 (by have := int_pow_pos hq2 2; omega)
      have h2 : 0 ≤ 143616 * p^2 - 20832 * q^2 := by omega
      exact Int.mul_nonneg h1 h2
    have hinner : 0 < 147456 * (p^2)^3 + 143616 * (p^2)^2 * q^2 - 20832 * p^2 * (q^2)^2 + (q^2)^3 := by
      have hdom' : 0 ≤ p^2 * q^2 * (143616 * p^2 - 20832 * q^2) :=
        Int.mul_nonneg (Int.mul_nonneg hp2 (by omega)) (by omega)
      grind
    have := Int.mul_pos hv3 hinner
    grind

/-- Lemma 2.5 (`W(1/2, l) > 1/4 > 1/5` for `l >= 1`): homogenized over all `c_0 = p / q` (`q > 0`).
    Proves all three all-positive polynomial certificates:
    (1) `2 * Aw^2 - 1024 * p^6 * (2*p^2 + q^2) > 0`,
    (2) `Rw > 0`,
    (3) `2 * Rw^2 - (2*p^2 + q^2) * Sw^2 > 0`. -/
theorem lemmaBprime_W_ge1 (p q : Int) (hq : 0 < q) :
    let Aw := 32 * p^4 + 56 * p^2 * q^2 + 17 * q^4
    let Rw := Aw^2 + 512 * p^6 * (2 * p^2 + q^2) - 288 * (2 * p^2 + q^2) * (4 * p^2 + q^2) * q^4
    let Sw := 64 * p^3 * Aw
    (0 < 2 * Aw^2 - 1024 * p^6 * (2 * p^2 + q^2)) ∧
    (0 < Rw) ∧
    (0 < 2 * Rw^2 - (2 * p^2 + q^2) * Sw^2) := by
  intro Aw Rw Sw
  have hu : 0 ≤ p^2 := int_sq_nonneg p
  have hv : 0 < q^2 := int_pow_pos hq 2
  have hAw_uv : Aw = 32 * (p^2)^2 + 56 * p^2 * q^2 + 17 * (q^2)^2 := by dsimp only [Aw]; grind
  have hRw_uv : Rw = 2048 * (p^2)^4 + 4096 * (p^2)^3 * q^2 + 1920 * (p^2)^2 * (q^2)^2 +
      176 * p^2 * (q^2)^3 + (q^2)^4 := by
    have hp6 : p^6 = (p^2)^3 := by grind
    have hq4 : q^4 = (q^2)^2 := by grind
    dsimp only [Rw]; rw [hAw_uv, hp6, hq4]
    generalize p^2 = u; generalize q^2 = v; grind
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * Aw^2 - 1024 * p^6 * (2 * p^2 + q^2) =
        2 * (3072 * (p^2)^3 * q^2 + 4224 * (p^2)^2 * (q^2)^2 + 1904 * p^2 * (q^2)^3 + 289 * (q^2)^4) := by
      have hp6 : p^6 = (p^2)^3 := by grind
      rw [hAw_uv, hp6]; generalize p^2 = u; generalize q^2 = v; grind
    rw [h1]
    have t1 : 0 ≤ (p^2)^3 * q^2 := Int.mul_nonneg (int_pow_nonneg hu 3) (by omega)
    have t2 : 0 ≤ (p^2)^2 * (q^2)^2 := Int.mul_nonneg (int_pow_nonneg hu 2) (by have := int_pow_pos hv 2; omega)
    have t3 : 0 ≤ p^2 * (q^2)^3 := Int.mul_nonneg hu (by have := int_pow_pos hv 3; omega)
    have t4 : 0 < (q^2)^4 := int_pow_pos hv 4
    grind
  · rw [hRw_uv]
    have t0 : 0 ≤ (p^2)^4 := int_pow_nonneg hu 4
    have t1 : 0 ≤ (p^2)^3 * q^2 := Int.mul_nonneg (int_pow_nonneg hu 3) (by omega)
    have t2 : 0 ≤ (p^2)^2 * (q^2)^2 := Int.mul_nonneg (int_pow_nonneg hu 2) (by have := int_pow_pos hv 2; omega)
    have t3 : 0 ≤ p^2 * (q^2)^3 := Int.mul_nonneg hu (by have := int_pow_pos hv 3; omega)
    have t4 : 0 < (q^2)^4 := int_pow_pos hv 4
    grind
  · have h3 : 2 * Rw^2 - (2 * p^2 + q^2) * Sw^2 =
        2 * (q^2)^4 * (49152 * (p^2)^4 + 92160 * (p^2)^3 * q^2 +
             34816 * (p^2)^2 * (q^2)^2 + 352 * p^2 * (q^2)^3 + (q^2)^4) := by
      have hSw2 : Sw^2 = 4096 * (p^2)^3 * Aw^2 := by dsimp only [Sw]; grind
      rw [hSw2, hRw_uv, hAw_uv]
      generalize p^2 = u; generalize q^2 = v; grind
    rw [h3]
    have t0 : 0 ≤ (p^2)^4 := int_pow_nonneg hu 4
    have t1 : 0 ≤ (p^2)^3 * q^2 := Int.mul_nonneg (int_pow_nonneg hu 3) (by omega)
    have t2 : 0 ≤ (p^2)^2 * (q^2)^2 := Int.mul_nonneg (int_pow_nonneg hu 2) (by have := int_pow_pos hv 2; omega)
    have t3 : 0 ≤ p^2 * (q^2)^3 := Int.mul_nonneg hu (by have := int_pow_pos hv 3; omega)
    have t4 : 0 < (q^2)^4 := int_pow_pos hv 4
    have hinner : 0 < 49152 * (p^2)^4 + 92160 * (p^2)^3 * q^2 +
        34816 * (p^2)^2 * (q^2)^2 + 352 * p^2 * (q^2)^3 + (q^2)^4 := by grind
    have := Int.mul_pos t4 hinner
    grind

/-- Lemma 2.5 (`tau = 1/2, l >= 1`, `gamma = 1/160`): homogenized over all `c_0 = p / q >= 0`
    (`p >= 0, q > 0`). Proves BOTH prefactor positivity (`P1 * p - P2 >= 0` giving `a1 * P1 - P2 > 0`,
    and `A4 > 0`) AND the exact degree-12 resultant `2 * A4^2 - (2*p^2 + q^2) * B4^2 > 0`. -/
theorem lemmaBprime_ge1_resultant (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    let P1 := 2 * (2 * p^2 + q^2) * (128 * p^2 + 143 * q^2)
    let Q := 80 * (8 * p^2 + 5 * q^2) * q^2
    let P2 := p * (512 * p^4 + 316 * p^2 * q^2 - 3 * q^4)
    let A4 := (4 * p^2 + 2 * q^2) * P1^2 + 4 * P2^2 - (4 * p^2 + q^2) * Q^2
    let B4 := 8 * P1 * P2
    (P1 * p - P2 = p * q^2 * (512 * p^2 + 289 * q^2) ∧ 0 ≤ P1 * p - P2) ∧
    (0 < A4) ∧
    (0 < 2 * A4^2 - (2 * p^2 + q^2) * B4^2) := by
  intro P1 Q P2 A4 B4
  have hu : 0 ≤ p^2 := int_sq_nonneg p
  have hv : 0 < q^2 := int_pow_pos hq 2
  have hP2sq : P2^2 = p^2 * (512 * (p^2)^2 + 316 * p^2 * q^2 - 3 * (q^2)^2)^2 := by
    dsimp only [P2]; grind
  have hA4_uv : A4 =
      2097152 * (p^2)^5 + 5210112 * (p^2)^4 * q^2 + 4358272 * (p^2)^3 * (q^2)^2 +
      1386176 * (p^2)^2 * (q^2)^3 + 122452 * p^2 * (q^2)^4 + 3592 * (q^2)^5 := by
    dsimp only [A4]; rw [hP2sq]; dsimp only [P1, Q]
    generalize p^2 = u; generalize q^2 = v; grind
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · dsimp only [P1, P2]; grind
    · have h1 : 0 ≤ p * q^2 := Int.mul_nonneg hp (by omega)
      have h2 : 0 ≤ 512 * p^2 + 289 * q^2 := by omega
      have := Int.mul_nonneg h1 h2
      dsimp only [P1, P2]; grind
  · rw [hA4_uv]
    have t0 : 0 ≤ (p^2)^5 := int_pow_nonneg hu 5
    have t1 : 0 ≤ (p^2)^4 * q^2 := Int.mul_nonneg (int_pow_nonneg hu 4) (by omega)
    have t2 : 0 ≤ (p^2)^3 * (q^2)^2 := Int.mul_nonneg (int_pow_nonneg hu 3) (by have := int_pow_pos hv 2; omega)
    have t3 : 0 ≤ (p^2)^2 * (q^2)^3 := Int.mul_nonneg (int_pow_nonneg hu 2) (by have := int_pow_pos hv 3; omega)
    have t4 : 0 ≤ p^2 * (q^2)^4 := Int.mul_nonneg hu (by have := int_pow_pos hv 4; omega)
    have t5 : 0 < (q^2)^5 := int_pow_pos hv 5
    grind
  · have hexp :
        2 * A4^2 - (2 * p^2 + q^2) * B4^2 =
          (q^2)^4 * (198642237440 * (p^2)^6 +
                     590138572800 * (p^2)^5 * q^2 +
                     643674734592 * (p^2)^4 * (q^2)^2 +
                     311133102080 * (p^2)^3 * (q^2)^3 +
                     59463983392 * (p^2)^2 * (q^2)^4 +
                     1712275840 * p^2 * (q^2)^5 +
                     25804928 * (q^2)^6) := by
      have hB4sq : B4^2 = 64 * P1^2 * P2^2 := by dsimp only [B4]; grind
      rw [hB4sq, hA4_uv, hP2sq]; dsimp only [P1]
      generalize p^2 = u; generalize q^2 = v; grind
    rw [hexp]
    have t0 : 0 ≤ (p^2)^6 := int_pow_nonneg hu 6
    have t1 : 0 ≤ (p^2)^5 * q^2 := Int.mul_nonneg (int_pow_nonneg hu 5) (by omega)
    have t2 : 0 ≤ (p^2)^4 * (q^2)^2 := Int.mul_nonneg (int_pow_nonneg hu 4) (by have := int_pow_pos hv 2; omega)
    have t3 : 0 ≤ (p^2)^3 * (q^2)^3 := Int.mul_nonneg (int_pow_nonneg hu 3) (by have := int_pow_pos hv 3; omega)
    have t4 : 0 ≤ (p^2)^2 * (q^2)^4 := Int.mul_nonneg (int_pow_nonneg hu 2) (by have := int_pow_pos hv 4; omega)
    have t5 : 0 ≤ p^2 * (q^2)^5 := Int.mul_nonneg hu (by have := int_pow_pos hv 5; omega)
    have t6 : 0 < (q^2)^6 := int_pow_pos hv 6
    have hv4 : 0 < (q^2)^4 := int_pow_pos hv 4
    have hinner : 0 < 198642237440 * (p^2)^6 + 590138572800 * (p^2)^5 * q^2 +
        643674734592 * (p^2)^4 * (q^2)^2 + 311133102080 * (p^2)^3 * (q^2)^3 +
        59463983392 * (p^2)^2 * (q^2)^4 + 1712275840 * p^2 * (q^2)^5 +
        25804928 * (q^2)^6 := by grind
    exact Int.mul_pos hv4 hinner

end PolyaAnnuliTwoTerm
