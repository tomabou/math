import NR15.Root.RC2
import NR15.Root.Grants

/-! The middle band. Normalize the scale to at least 4096 and at
least 16 times the total mass. Reset after more than one eighth
of the integral gate's worth of weighted uses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset Real NR15.Cost
variable {F I J M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {Y : J → Type}
  {a b c : ∀ i, Y i} {u : ∀ i, Y i → M} {rank : ∀ i, Y i → ℕ} {g G z Z : ℕ}
  {H W : Finset J} {owner : I → J} {L : ∀ i, Y i → Finset I} {raw : J → Finset I → M}
  {mass : J → ℕ} {d R C t q : ℕ}

theorem Walk.distinct (h : Walk rank H a b g W z Z) :
    W.card ≤ z + (univ \ H).card := by
  have split : (W ∩ H).card ≤ z := by
    induction h with
    | start => simp
    | @next b c g z Z W w rise ih =>
      rw [union_inter_distrib_right]
      exact (card_union_le _ _).trans (Nat.add_le_add_right ih _)
  have le := card_le_card (sdiff_subset_sdiff (subset_univ W) (Subset.refl H))
  have := card_inter_add_card_sdiff W H
  omega

theorem gate_sqrt (d : ℕ) (hr : 0 < R) :
    √(R:ℝ) ≤ 2 * gate d R 1 ∧ (gate d R 1:ℝ) ≤ √(R:ℝ) := by
  have e := gate_lower d hr (Nat.zero_lt_one)
  have f : √(R:ℝ) ≤ (R:ℝ)^cutoff d := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
      (by linarith [cutoff_lower d])
  simpa only [Nat.cast_one,sqrt_one,mul_one,min_eq_left f] using
    And.intro e (gate_upper d R 1).1

theorem few (d : ℕ) (hr : 0 < R) (small : 16 * ∑ i, mass i ≤ R) :
    8 * ((univ \ thin mass (gate d R 1)).card:ℝ) ≤ √(R:ℝ) := by
  let H := thin mass (gate d R 1)
  have p : 0 < √(R:ℝ) := by positivity
  have v : (16:ℝ)*((univ \ H).card*gate d R 1 : ℝ) ≤ R := by
    exact_mod_cast (Nat.mul_le_mul_left 16 (bulky mass (gate d R 1))).trans small
  apply le_of_mul_le_mul_right _ p
  rw [Real.mul_self_sqrt (by positivity)]
  have e := mul_le_mul_of_nonneg_left (gate_sqrt d hr).1
    (Nat.cast_nonneg (α:=ℝ) (univ \ H).card)
  change (8:ℝ) * (univ \ H).card * √(R:ℝ) ≤ R
  linarith

theorem limit_mid (large : 4096 ≤ R) (mid : G^5 ≤ R) :
    8*(G:ℝ) ≤ √(R:ℝ) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast (show (8*G)^2 ≤ R by
    by_cases h : 4 ≤ G
    · have q := Nat.pow_le_pow_left h 3
      calc
        _ = 4^3 * G^2 := by ring
        _ ≤ G^3 * G^2 := Nat.mul_le_mul_right _ q
        _ = G^5 := by ring
        _ ≤ _ := mid
    exact (Nat.pow_le_pow_left (show 8*G ≤ 64 by omega) 2).trans large)

structure Medium (d R G : ℕ) (mass : J → ℕ) : Prop where
  large : 4096 ≤ R
  lo : R ≤ G^8
  hi : G^5 < R
  budget : 16 * ∑ i, mass i ≤ R

namespace Medium
variable (m : Medium d R G mass)
include m

theorem pos : 0 < R := by have := m.large; omega
theorem cap : 0 < G := by
  have := m.pos
  have := m.lo
  by_contra! e
  simp [show G = 0 by omega] at this
  omega

theorem band : Short.useMedium R G := by
  simpa [Short.useMedium] using And.intro m.lo m.hi

theorem gate_eq : selectGate d R G = gate d R 1 := by
  simp [selectGate,m.lo.not_gt,m.hi]

theorem width (h : Walk rank (thin mass (selectGate d R G)) a b g W z Z) (cap : g ≤ G)
    (open_ : 8*z ≤ gate d R 1) (footprint : q ≤ 2 * (W.card + g)) : (q:ℝ) ≤ √(R:ℝ) := by
  have w := h.distinct
  rw [m.gate_eq] at w
  have c : (8:ℝ)*z ≤ √(R:ℝ) := (show (8:ℝ)*z ≤ gate d R 1 by exact_mod_cast open_).trans
    (gate_sqrt d m.pos).2
  have d1 := few d m.pos m.budget
  have g1 := limit_mid m.large m.hi.le
  have k : (q:ℝ) ≤ 2*(z + (univ \ thin mass (gate d R 1)).card + (G:ℝ)) := by
    exact_mod_cast footprint.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add w cap))
  linarith [sqrt_nonneg (R:ℝ)]

theorem ready (h : Walk rank (thin mass (selectGate d R G)) a b g W z Z) (cap : g ≤ G)
    (open_ : 8*z ≤ gate d R 1) (footprint : q ≤ 2 * (W.card + g)) :
    Short.Ready R G q (1/2) (2+Short.level R G/2) := by
  have v := m.width h cap open_ footprint
  rw [le_sqrt (by positivity) (by positivity)] at v
  exact Short.Ready.medium (by have := m.large; omega) m.cap m.band (by exact_mod_cast v)

theorem close (h : Walk rank (thin mass (selectGate d R G)) a b g W z Z) (cap : g ≤ G)
    (done : gate d R 1 < 8*z) (footprint : q ≤ 2 * (W.card + g)) :
    (R:ℝ) + √(R:ℝ)*q ≤ 32*√(R:ℝ)*z := by
  have w := h.distinct
  rw [m.gate_eq] at w
  have e := (gate_sqrt d m.pos).1
  have t : (gate d R 1:ℝ) ≤ 8*(z:ℝ) := by exact_mod_cast done.le
  have d1 := few d m.pos m.budget
  have g1 := limit_mid m.large m.hi.le
  have k : (q:ℝ) ≤ 2*(z + (univ \ thin mass (gate d R 1)).card + (G:ℝ)) := by
    exact_mod_cast footprint.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add w cap))
  have a : √(R:ℝ) + q ≤ 32*z := by linarith
  have b := mul_le_mul_of_nonneg_left a (sqrt_nonneg (R:ℝ))
  rw [mul_add,mul_self_sqrt (by positivity)] at b
  exact b.trans_eq (by ring)

end Medium
end NR15.Root.Slots
