/-
  PolyaAnnuliTwoTerm/Assembly.lean

  Exact, zero-Mathlib, zero-sorry Lean 4 (v4.36.0) formalization of the main
  algebraic assembly theorems:
    1. Telescoping quadrature assembly (Regime I):
         per-cell `2*E_j - 1 >= c0 * (x_{j-1} - x_j)` ==> `Q_n >= c0 * (x_0 - x_n)`.
    2. Exact Case 1 ball-comparison split (`0 <= mu <= 1`):
         `4*DA >= 4*DK - 1`, `20*DK >= 7`, `28*DK >= dK`, `4*da <= 7*dK` ==> `450*DA >= da`.
    3. Exact Corollary 3 confocal elliptic annulus area-excess identity and
       strict upper bound `b1*(a1 - b1) < b2*(a2 - b2)`.
-/

import PolyaAnnuliTwoTerm.PolynomialCerts

namespace PolyaAnnuliTwoTerm

open LinOrdRing

section OrderedRingAssembly

variable {R : Type} [LinOrdRing R]

local notation "𝟘" => LinOrdRing.zero
local notation "𝟙" => LinOrdRing.one
local infixl:65 " ⊞ " => LinOrdRing.add
local prefix:75 "⊖" => LinOrdRing.neg
local infixl:70 " ⊠ " => LinOrdRing.mul
local infixl:65 " ⊟ " => LinOrdRing.sub
local infix:50 " ≼ " => LinOrdRing.le
local infix:50 " ≺ " => LinOrdRing.lt

/-- Finite sum in an arbitrary `LinOrdRing`. -/
def ringSum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 𝟘
  | n + 1 => ringSum n f ⊞ f n

/-- Exact telescoping sum: `sum_{j = 0}^{n - 1} (x j - x (j + 1)) = x 0 - x n`. -/
theorem ringSum_telescope (n : Nat) (x : Nat → R) :
    ringSum n (fun j => x j ⊟ x (j + 1)) = x 0 ⊟ x n := by
  induction n with
  | zero =>
    change 𝟘 = x 0 ⊞ ⊖(x 0)
    rw [add_neg]
  | succ n ih =>
    change ringSum n (fun j => x j ⊟ x (j + 1)) ⊞ (x n ⊟ x (n + 1)) = x 0 ⊟ x (n + 1)
    rw [ih]
    unfold LinOrdRing.sub
    rw [add_assoc, ← add_assoc (⊖(x n)), neg_add_self, zero_add]

theorem ringSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    ringSum n (fun j => c ⊠ f j) = c ⊠ ringSum n f := by
  induction n with
  | zero =>
    change 𝟘 = c ⊠ 𝟘
    rw [mul_zero]
  | succ n ih =>
    change ringSum n (fun j => c ⊠ f j) ⊞ (c ⊠ f n) = c ⊠ (ringSum n f ⊞ f n)
    rw [ih, left_distrib]

theorem ringSum_le_ringSum (n : Nat) (f g : Nat → R)
    (h : ∀ j, j < n → f j ≼ g j) :
    ringSum n f ≼ ringSum n g := by
  induction n with
  | zero => exact le_refl 𝟘
  | succ n ih =>
    change (ringSum n f ⊞ f n) ≼ (ringSum n g ⊞ g n)
    exact add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

/-- Exact Regime I telescoping quadrature assembly:
    if every cell `j < n` satisfies `margin j >= c0 * (x j - x (j + 1))`, then
      `sum_{j < n} margin j >= c0 * (x 0 - x n)`. -/
theorem telescoping_quadrature_assembly (n : Nat) (c0 : R) (margin x : Nat → R)
    (hcell : ∀ j, j < n → (c0 ⊠ (x j ⊟ x (j + 1))) ≼ margin j) :
    (c0 ⊠ (x 0 ⊟ x n)) ≼ ringSum n margin := by
  rw [← ringSum_telescope n x, ← ringSum_mul_left]
  exact ringSum_le_ringSum n (fun j => c0 ⊠ (x j ⊟ x (j + 1))) margin hcell

/-- Helper: cancellation of a strictly positive left factor in `≼`. -/
theorem le_of_mul_le_mul_left {a b c : R} (hc : 𝟘 ≺ c) (h : (c ⊠ a) ≼ (c ⊠ b)) : a ≼ b := by
  rcases le_total a b with hok | hba
  · exact hok
  · by_cases hlt : b ≺ a
    · have hcmul := mul_lt_mul_of_pos_left hlt hc
      exact False.elim (((lt_iff_le_not_le _ _).mp hcmul).2 h)
    · rw [lt_iff_le_not_le] at hlt
      exact Classical.byContradiction (fun hnot => hlt ⟨hba, hnot⟩)

/-- Exact Case 1 (small hole `0 <= mu <= 1`) arithmetic assembly in cleared-denominator form:
    Given:
      - `4 * DA >= 4 * DK - 1` (since `mu^2 <= 1`),
      - `20 * DK >= 7` (from `Q_1^K > 7/20`),
      - `28 * DK >= dK` (where `dK = K - x_K(n_K)`),
      - `4 * da <= 7 * dK` (concavity of `K - x_K`),
      - `0 <= da`,
    we conclude `450 * DA >= da`. -/
theorem case1_ball_comparison_assembly {DA DK dK da : R}
    (h1 : (natCast 4 ⊠ DK) ⊟ 𝟙 ≼ (natCast 4 ⊠ DA))
    (h2 : natCast 7 ≼ (natCast 20 ⊠ DK))
    (h3 : dK ≼ (natCast 28 ⊠ DK))
    (h4 : (natCast 4 ⊠ da) ≼ (natCast 7 ⊠ dK))
    (hda : 𝟘 ≼ da) :
    da ≼ (natCast 450 ⊠ DA) := by
  have hnat_add : ∀ a b : Nat, (natCast (a + b) : R) = natCast a ⊞ natCast b := by
    intro a b
    induction b with
    | zero =>
      change natCast a = natCast a ⊞ 𝟘
      rw [add_zero]
    | succ b ih =>
      change natCast (a + b) ⊞ 𝟙 = natCast a ⊞ (natCast b ⊞ 𝟙)
      rw [ih, add_assoc]
  have hnat_mul : ∀ a b : Nat, (natCast (a * b) : R) = natCast a ⊠ natCast b := by
    intro a b
    induction b with
    | zero =>
      change 𝟘 = natCast a ⊠ 𝟘
      rw [mul_zero]
    | succ b ih =>
      have : a * (b + 1) = a * b + a := Nat.mul_succ a b
      rw [this, hnat_add, ih]
      change (natCast a ⊠ natCast b) ⊞ natCast a = natCast a ⊠ (natCast b ⊞ 𝟙)
      rw [left_distrib, mul_one]
  have h7pos : 𝟘 ≼ (natCast 7 : R) := le_of_lt (zero_lt_natCast_succ 6)
  have s1 : (natCast 7 ⊠ ((natCast 4 ⊠ DK) ⊟ 𝟙)) ≼ (natCast 7 ⊠ (natCast 4 ⊠ DA)) :=
    mul_le_mul_of_nonneg_left h1 h7pos
  have s1_lhs : (natCast 8 ⊠ DK) ≼ (natCast 7 ⊠ ((natCast 4 ⊠ DK) ⊟ 𝟙)) := by
    apply le_of_sub_nonneg
    have hid :
        (natCast 7 ⊠ ((natCast 4 ⊠ DK) ⊟ 𝟙)) ⊟ (natCast 8 ⊠ DK) =
        (natCast 20 ⊠ DK) ⊟ natCast 7 := by
      unfold LinOrdRing.sub
      rw [left_distrib, mul_neg, mul_one, ← mul_assoc, ← hnat_mul 7 4]
      have h28 : (natCast 28 : R) = natCast 20 ⊞ natCast 8 := hnat_add 20 8
      rw [h28, right_distrib]
      rw [add_assoc (natCast 20 ⊠ DK), add_assoc (natCast 20 ⊠ DK),
          add_assoc (natCast 8 ⊠ DK), add_comm (⊖(natCast 7)) (⊖(natCast 8 ⊠ DK)),
          ← add_assoc (natCast 8 ⊠ DK), add_neg, zero_add]
    rw [hid]
    exact sub_nonneg_of_le h2
  have s1_final : (natCast 8 ⊠ DK) ≼ (natCast 28 ⊠ DA) := by
    have h28 : natCast 7 ⊠ (natCast 4 ⊠ DA) = natCast 28 ⊠ DA := by
      rw [← mul_assoc, ← hnat_mul 7 4]
    rw [← h28]
    exact le_trans _ _ _ s1_lhs s1
  have h28pos : 𝟘 ≼ (natCast 28 : R) := le_of_lt (zero_lt_natCast_succ 27)
  have h8pos : 𝟘 ≼ (natCast 8 : R) := le_of_lt (zero_lt_natCast_succ 7)
  have s2 : (natCast 8 ⊠ dK) ≼ (natCast 784 ⊠ DA) := by
    have a1 := mul_le_mul_of_nonneg_left s1_final h28pos
    have a2 := mul_le_mul_of_nonneg_left h3 h8pos
    have heq1 : natCast 28 ⊠ (natCast 8 ⊠ DK) = natCast 8 ⊠ (natCast 28 ⊠ DK) := by
      rw [← mul_assoc, mul_comm (natCast 28) (natCast 8), mul_assoc]
    have heq2 : natCast 28 ⊠ (natCast 28 ⊠ DA) = natCast 784 ⊠ DA := by
      rw [← mul_assoc, ← hnat_mul 28 28]
    rw [heq1, heq2] at a1
    exact le_trans _ _ _ a2 a1
  have s3 : (natCast 32 ⊠ da) ≼ (natCast 5488 ⊠ DA) := by
    have a1 := mul_le_mul_of_nonneg_left s2 h7pos
    have a2 := mul_le_mul_of_nonneg_left h4 h8pos
    have heq1 : natCast 7 ⊠ (natCast 8 ⊠ dK) = natCast 8 ⊠ (natCast 7 ⊠ dK) := by
      rw [← mul_assoc, mul_comm (natCast 7) (natCast 8), mul_assoc]
    have heq2 : natCast 7 ⊠ (natCast 784 ⊠ DA) = natCast 5488 ⊠ DA := by
      rw [← mul_assoc, ← hnat_mul 7 784]
    have heq3 : natCast 8 ⊠ (natCast 4 ⊠ da) = natCast 32 ⊠ da := by
      rw [← mul_assoc, ← hnat_mul 8 4]
    rw [heq1, heq2] at a1
    rw [heq3] at a2
    exact le_trans _ _ _ a2 a1
  have h32pos : 𝟘 ≺ (natCast 32 : R) := zero_lt_natCast_succ 31
  have h5488pos : 𝟘 ≺ (natCast 5488 : R) := zero_lt_natCast_succ 5487
  have hDA_nonneg : 𝟘 ≼ DA := by
    have h32da : 𝟘 ≼ (natCast 32 ⊠ da) := mul_nonneg _ _ (le_of_lt h32pos) hda
    have h5488DA : (natCast 5488 ⊠ 𝟘) ≼ (natCast 5488 ⊠ DA) := by
      rw [mul_zero]
      exact le_trans _ _ _ h32da s3
    exact le_of_mul_le_mul_left h5488pos h5488DA
  have h14400 : (natCast 5488 ⊠ DA) ≼ (natCast 32 ⊠ (natCast 450 ⊠ DA)) := by
    have heq : natCast 32 ⊠ (natCast 450 ⊠ DA) = natCast 14400 ⊠ DA := by
      rw [← mul_assoc, ← hnat_mul 32 450]
    rw [heq]
    have hdiff : (natCast 14400 : R) = natCast 5488 ⊞ natCast 8912 := hnat_add 5488 8912
    rw [hdiff, right_distrib]
    have h8912 : 𝟘 ≼ (natCast 8912 ⊠ DA) :=
      mul_nonneg _ _ (le_of_lt (zero_lt_natCast_succ 8911)) hDA_nonneg
    have hadd := add_le_add_left 𝟘 (natCast 8912 ⊠ DA) (natCast 5488 ⊠ DA) h8912
    rw [add_zero] at hadd
    exact hadd
  exact le_of_mul_le_mul_left h32pos (le_trans _ _ _ s3 h14400)

/-- Exact Corollary 3 (Confocal Elliptic Annuli) algebraic area-excess identity (cleared by `b2^2`):
    For ANY `a1, b1, a2, b2` in ANY linearly ordered ring satisfying `a2^2 - b2^2 = 1`:
      `b2^2 * (a2^2 - (a2*b2 - a1*b1)) - a2^2 * b1^2
       = (b2^2 - b1^2) - b2^2 * (b2*(a2 - b2) - b1*(a1 - b1))`. -/
theorem confocal_annulus_area_excess_identity {a1 b1 a2 b2 : R}
    (h1 : (a1 ⊠ a1) ⊟ (b1 ⊠ b1) = 𝟙)
    (h2 : (a2 ⊠ a2) ⊟ (b2 ⊠ b2) = 𝟙) :
    ((b2 ⊠ b2) ⊠ ((a2 ⊠ a2) ⊟ ((a2 ⊠ b2) ⊟ (a1 ⊠ b1)))) ⊟ ((a2 ⊠ a2) ⊠ (b1 ⊠ b1)) =
    ((b2 ⊠ b2) ⊟ (b1 ⊠ b1)) ⊟
      ((b2 ⊠ b2) ⊠ ((b2 ⊠ (a2 ⊟ b2)) ⊟ (b1 ⊠ (a1 ⊟ b1)))) := by
  have ha2 : a2 ⊠ a2 = (b2 ⊠ b2) ⊞ 𝟙 := by
    have := congrArg (fun x => x ⊞ (b2 ⊠ b2)) h2
    unfold LinOrdRing.sub at this
    rw [add_assoc, neg_add_self, add_zero, add_comm 𝟙] at this
    exact this
  have _ := h1
  unfold LinOrdRing.sub
  rw [ha2]
  have h1_lhs :
      ((b2 ⊠ b2) ⊠ (((b2 ⊠ b2) ⊞ 𝟙) ⊞ ⊖((a2 ⊠ b2) ⊞ ⊖(a1 ⊠ b1)))) ⊞ ⊖(((b2 ⊠ b2) ⊞ 𝟙) ⊠ (b1 ⊠ b1)) =
      (((b2 ⊠ b2) ⊠ (b2 ⊠ b2)) ⊞ (b2 ⊠ b2)) ⊞
        ((⊖((b2 ⊠ b2) ⊠ (a2 ⊠ b2)) ⊞ ((b2 ⊠ b2) ⊠ (a1 ⊠ b1))) ⊞
          (⊖((b2 ⊠ b2) ⊠ (b1 ⊠ b1)) ⊞ ⊖(b1 ⊠ b1))) := by
    rw [neg_add, neg_neg, left_distrib, left_distrib, left_distrib, mul_one, mul_neg,
        right_distrib, one_mul, neg_add, add_assoc]
  have h1_rhs :
      ((b2 ⊠ b2) ⊞ ⊖(b1 ⊠ b1)) ⊞
        ⊖((b2 ⊠ b2) ⊠ ((b2 ⊠ (a2 ⊞ ⊖b2)) ⊞ ⊖(b1 ⊠ (a1 ⊞ ⊖b1)))) =
      (((b2 ⊠ b2) ⊠ (b2 ⊠ b2)) ⊞ (b2 ⊠ b2)) ⊞
        ((⊖((b2 ⊠ b2) ⊠ (a2 ⊠ b2)) ⊞ ((b2 ⊠ b2) ⊠ (a1 ⊠ b1))) ⊞
          (⊖((b2 ⊠ b2) ⊠ (b1 ⊠ b1)) ⊞ ⊖(b1 ⊠ b1))) := by
    rw [left_distrib, left_distrib, mul_neg, mul_neg, neg_add, neg_neg,
        left_distrib, left_distrib, left_distrib,
        mul_neg, mul_neg, mul_neg, neg_add, neg_neg,
        mul_comm b2 a2, mul_comm b1 a1]
    generalize (b2 ⊠ b2) ⊠ (b2 ⊠ b2) = T1
    generalize ⊖((b2 ⊠ b2) ⊠ (a2 ⊠ b2)) = T3
    generalize (b2 ⊠ b2) ⊠ (a1 ⊠ b1) = T4
    generalize ⊖((b2 ⊠ b2) ⊠ (b1 ⊠ b1)) = T5
    generalize ⊖(b1 ⊠ b1) = T6
    generalize b2 ⊠ b2 = T2
    have normL : (T2 ⊞ T6) ⊞ ((T3 ⊞ T1) ⊞ (T4 ⊞ T5)) =
        T1 ⊞ (T2 ⊞ (T3 ⊞ (T4 ⊞ (T5 ⊞ T6)))) := by
      rw [add_comm T3 T1, add_assoc T1 T3, add_comm (T2 ⊞ T6), add_assoc T1,
          add_comm (T3 ⊞ (T4 ⊞ T5)) (T2 ⊞ T6), add_assoc T2 T6,
          add_comm T6 (T3 ⊞ (T4 ⊞ T5)), add_assoc T3, add_assoc T4, add_comm T5 T6]
    have normR : (T1 ⊞ T2) ⊞ ((T3 ⊞ T4) ⊞ (T5 ⊞ T6)) =
        T1 ⊞ (T2 ⊞ (T3 ⊞ (T4 ⊞ (T5 ⊞ T6)))) := by
      rw [add_assoc T1, add_assoc T3]
    rw [normL, normR]
  rw [h1_lhs, h1_rhs]

/-- Strict positivity of `b2 * (a2 - b2) - b1 * (a1 - b1)` for `a1, b1, a2, b2 > 0`
    with `a1^2 - b1^2 = 1`, `a2^2 - b2^2 = 1`, and `b1 < b2`. -/
theorem confocal_monotone_gap {a1 b1 a2 b2 : R}
    (ha1 : 𝟘 ≺ a1) (hb1 : 𝟘 ≺ b1) (ha2 : 𝟘 ≺ a2) (hb2 : 𝟘 ≺ b2)
    (h1 : (a1 ⊠ a1) ⊟ (b1 ⊠ b1) = 𝟙)
    (h2 : (a2 ⊠ a2) ⊟ (b2 ⊠ b2) = 𝟙)
    (hblt : b1 ≺ b2) :
    (b1 ⊠ (a1 ⊟ b1)) ≺ (b2 ⊠ (a2 ⊟ b2)) := by
  have ha1sq : a1 ⊠ a1 = (b1 ⊠ b1) ⊞ 𝟙 := by
    have := congrArg (fun x => x ⊞ (b1 ⊠ b1)) h1
    unfold LinOrdRing.sub at this
    rw [add_assoc, neg_add_self, add_zero, add_comm 𝟙] at this
    exact this
  have ha2sq : a2 ⊠ a2 = (b2 ⊠ b2) ⊞ 𝟙 := by
    have := congrArg (fun x => x ⊞ (b2 ⊠ b2)) h2
    unfold LinOrdRing.sub at this
    rw [add_assoc, neg_add_self, add_zero, add_comm 𝟙] at this
    exact this
  have hsq_diff : ((b2 ⊠ a1) ⊠ (b2 ⊠ a1)) ⊟ ((b1 ⊠ a2) ⊠ (b1 ⊠ a2)) =
      (b2 ⊠ b2) ⊟ (b1 ⊠ b1) := by
    have e1 : (b2 ⊠ a1) ⊠ (b2 ⊠ a1) = (b2 ⊠ b2) ⊠ (a1 ⊠ a1) := by
      rw [mul_assoc, ← mul_assoc a1 b2 a1, mul_comm a1 b2, mul_assoc b2 a1 a1, ← mul_assoc]
    have e2 : (b1 ⊠ a2) ⊠ (b1 ⊠ a2) = (b1 ⊠ b1) ⊠ (a2 ⊠ a2) := by
      rw [mul_assoc, ← mul_assoc a2 b1 a2, mul_comm a2 b1, mul_assoc b1 a2 a2, ← mul_assoc]
    rw [e1, e2, ha1sq, ha2sq, left_distrib, left_distrib, mul_one, mul_one]
    unfold LinOrdRing.sub
    rw [neg_add, mul_comm (b1 ⊠ b1) (b2 ⊠ b2)]
    generalize (b2 ⊠ b2) ⊠ (b1 ⊠ b1) = X
    rw [add_assoc X, add_comm (b2 ⊠ b2), ← add_assoc X,
        ← add_assoc X, add_neg, zero_add, add_comm]
  have hb2_add_b1_pos : 𝟘 ≺ (b2 ⊞ b1) := by
    have h := add_lt_add_left b2 hb1
    rw [add_zero] at h
    exact lt_trans hb2 h
  have hb2_sub_b1_pos : 𝟘 ≺ ((b2 ⊠ b2) ⊟ (b1 ⊠ b1)) := by
    have hid : (b2 ⊠ b2) ⊟ (b1 ⊠ b1) = (b2 ⊟ b1) ⊠ (b2 ⊞ b1) := by
      unfold LinOrdRing.sub
      rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul,
          mul_comm b1 b2, add_assoc, ← add_assoc (b2 ⊠ b1), add_neg, zero_add]
    rw [hid]
    exact mul_pos _ _ (sub_pos_of_lt hblt) hb2_add_b1_pos
  have hb1a2_lt : (b1 ⊠ a2) ≺ (b2 ⊠ a1) := by
    have hp1 : 𝟘 ≺ (b1 ⊠ a2) := mul_pos b1 a2 hb1 ha2
    have hp2 : 𝟘 ≺ (b2 ⊠ a1) := mul_pos b2 a1 hb2 ha1
    have hcontra_fn : (b2 ⊠ a1) ≼ (b1 ⊠ a2) → False := by
      intro hrev
      have hsq_le : ((b2 ⊠ a1) ⊠ (b2 ⊠ a1)) ≼ ((b1 ⊠ a2) ⊠ (b1 ⊠ a2)) := by
        have s1 := mul_le_mul_of_nonneg_left hrev (le_of_lt hp2)
        have s2 := mul_le_mul_of_nonneg_left hrev (le_of_lt hp1)
        rw [mul_comm (b1 ⊠ a2) (b2 ⊠ a1)] at s2
        exact le_trans _ _ _ s1 s2
      have hlt_sq := lt_of_sub_pos (by rw [hsq_diff]; exact hb2_sub_b1_pos)
      exact ((lt_iff_le_not_le _ _).mp hlt_sq).2 hsq_le
    rcases le_total (b2 ⊠ a1) (b1 ⊠ a2) with hbad | hok
    · exact False.elim (hcontra_fn hbad)
    · rw [lt_iff_le_not_le]
      exact ⟨hok, hcontra_fn⟩
  have hprod1 : (a1 ⊞ b1) ⊠ (a1 ⊟ b1) = 𝟙 := by
    rw [← h1]; unfold LinOrdRing.sub
    rw [right_distrib, left_distrib, left_distrib, mul_neg, mul_neg, mul_comm b1 a1,
        add_assoc, ← add_assoc (⊖(a1 ⊠ b1)), neg_add_self, zero_add]
  have hprod2 : (a2 ⊞ b2) ⊠ (a2 ⊟ b2) = 𝟙 := by
    rw [← h2]; unfold LinOrdRing.sub
    rw [right_distrib, left_distrib, left_distrib, mul_neg, mul_neg, mul_comm b2 a2,
        add_assoc, ← add_assoc (⊖(a2 ⊠ b2)), neg_add_self, zero_add]
  have hfactor :
      ((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) ⊠ ((b2 ⊠ (a2 ⊟ b2)) ⊟ (b1 ⊠ (a1 ⊟ b1))) =
      (b2 ⊠ a1) ⊟ (b1 ⊠ a2) := by
    unfold LinOrdRing.sub
    rw [left_distrib, mul_neg]
    have t1 : ((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) ⊠ (b2 ⊠ (a2 ⊞ ⊖b2)) = b2 ⊠ (a1 ⊞ b1) := by
      have : ((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) ⊠ (b2 ⊠ (a2 ⊞ ⊖b2)) =
          (b2 ⊠ (a1 ⊞ b1)) ⊠ ((a2 ⊞ b2) ⊠ (a2 ⊞ ⊖b2)) := by
        rw [mul_assoc (a1 ⊞ b1), mul_comm (a2 ⊞ b2) (b2 ⊠ _), ← mul_assoc,
            ← mul_assoc (a1 ⊞ b1) b2, mul_comm (a1 ⊞ b1) b2, mul_assoc (b2 ⊠ (a1 ⊞ b1)),
            mul_comm (a2 ⊞ ⊖b2) (a2 ⊞ b2)]
      rw [this]
      change (b2 ⊠ (a1 ⊞ b1)) ⊠ ((a2 ⊞ b2) ⊠ (a2 ⊟ b2)) = _
      rw [hprod2, mul_one]
    have t2 : ((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) ⊠ (b1 ⊠ (a1 ⊞ ⊖b1)) = b1 ⊠ (a2 ⊞ b2) := by
      have : ((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) ⊠ (b1 ⊠ (a1 ⊞ ⊖b1)) =
          (b1 ⊠ (a2 ⊞ b2)) ⊠ ((a1 ⊞ b1) ⊠ (a1 ⊞ ⊖b1)) := by
        rw [mul_comm (a1 ⊞ b1) (a2 ⊞ b2), mul_assoc (a2 ⊞ b2), mul_comm (a1 ⊞ b1) (b1 ⊠ _),
            ← mul_assoc, ← mul_assoc (a2 ⊞ b2) b1, mul_comm (a2 ⊞ b2) b1,
            mul_assoc (b1 ⊠ (a2 ⊞ b2)), mul_comm (a1 ⊞ ⊖b1) (a1 ⊞ b1)]
      rw [this]
      change (b1 ⊠ (a2 ⊞ b2)) ⊠ ((a1 ⊞ b1) ⊠ (a1 ⊟ b1)) = _
      rw [hprod1, mul_one]
    rw [t1, t2, left_distrib, left_distrib, neg_add, mul_comm b1 b2]
    rw [add_assoc (b2 ⊠ a1), add_comm (⊖(b1 ⊠ a2)) (⊖(b2 ⊠ b1)), ← add_assoc (b2 ⊠ b1),
        add_neg, zero_add]
  have h1pos : 𝟘 ≺ (a1 ⊞ b1) := by
    have h := add_lt_add_left a1 hb1
    rw [add_zero] at h
    exact lt_trans ha1 h
  have h2pos : 𝟘 ≺ (a2 ⊞ b2) := by
    have h := add_lt_add_left a2 hb2
    rw [add_zero] at h
    exact lt_trans ha2 h
  have hPpos : 𝟘 ≺ ((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) := mul_pos _ _ h1pos h2pos
  have hprod_pos : 𝟘 ≺ (((a1 ⊞ b1) ⊠ (a2 ⊞ b2)) ⊠ ((b2 ⊠ (a2 ⊟ b2)) ⊟ (b1 ⊠ (a1 ⊟ b1)))) := by
    rw [hfactor]
    exact sub_pos_of_lt hb1a2_lt
  apply lt_of_sub_pos
  rcases le_total ((b2 ⊠ (a2 ⊟ b2)) ⊟ (b1 ⊠ (a1 ⊟ b1))) 𝟘 with hbad | hok
  · have hmul := mul_le_mul_of_nonneg_left hbad (le_of_lt hPpos)
    rw [mul_zero] at hmul
    exact False.elim (((lt_iff_le_not_le _ _).mp hprod_pos).2 hmul)
  · rw [lt_iff_le_not_le]
    refine ⟨hok, fun hrev => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hrev (le_of_lt hPpos)
    rw [mul_zero] at hmul
    exact ((lt_iff_le_not_le _ _).mp hprod_pos).2 hmul

end OrderedRingAssembly

end PolyaAnnuliTwoTerm
