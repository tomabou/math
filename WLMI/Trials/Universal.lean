import WLMI.Trials.RetryBound
import WLMI.Reduction.Wide

/-! # Combining column regimes, including all boundary sizes -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}

def ceiling := (2:ℕ)^1000+100000000

theorem density (h : Domain r n) (hg : ¬ Thick r n) :
    r ≤ (ceiling*logR r)^20 := by
  have hl := log_pos h.pos
  have hh : 2^1000 ≤ ceiling := Nat.le_add_right ..
  have he : 100000000 ≤ ceiling := Nat.le_add_left ..
  rcases not_and_or.mp hg with ht|ht
  · have hr : r ≤ rank r := by unfold rank; omega
    exact (hr.trans (le_of_not_ge ht)).trans
      ((hh.trans (Nat.le_mul_of_pos_right _ hl)).trans (Nat.le_self_pow (by decide) _))
  · have hs : side r ≤ ceiling*logR r := by
      exact le_trans (by have := h.height_bound; omega : side r ≤ 100000000*logR r)
        (Nat.mul_le_mul_right _ he)
    have hr : r ≤ rank r := by unfold rank; omega
    exact hr.trans ((Spine.side_lo _).trans (Nat.pow_le_pow_left hs _))

theorem narrow_bound (h : Domain r n) (hg : ¬ Thick r n) (hd : 40 ≤ d) :
    n*r^3 ≤ budget (ceiling^40) d n r := by
  have hv := Nat.pow_le_pow_left (density h hg) 2
  rw [← pow_mul,show 20*2=40 by decide,mul_pow] at hv
  calc
    _ = n*r*r^2 := by ring
    _ ≤ n*r*(ceiling^40*logR r^40) := Nat.mul_le_mul_left _ hv
    _ = ceiling^40*n*r*logR r^40 := by generalize ceiling^40=c; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (Nat.pow_le_pow_right (log_pos h.pos) hd)

theorem more (hr : 0 < r) (ha : a ≤ b) (hk : k ≤ d) :
    budget a k n r ≤ budget b d n r :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)))
    (Nat.pow_le_pow_right (log_pos hr) hk)

end WLMI.Epilogue
end

/-!
# A common command tree for all fields

For each permitted pair of dimensions, both the instruction tree and
the source of independent bits are fixed before the scalar type is supplied.
All nontrivial operations inside a trial, verification, retries and the
deterministic solver are composed from the same unit-cost primitives.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}
namespace Resources
variable (R : Resources)
open WLMI.Uniform

def commonCost := 96010*(R.coefficient+ceiling^40)

def threshold (r n : ℕ) := budget (R.coefficient + ceiling^40) R.exponent n r

theorem enough (h : Domain r n) (hs : ¬ n*r^3 ≤ R.threshold r n) : Thick r n := by
  by_contra hq
  exact hs ((narrow_bound h hq (by have := R.large; unfold exponent; omega : 40 ≤ R.exponent)).trans
    (more h.pos (Nat.le_add_left ..) le_rfl))

theorem easy (h : Domain r n) (hs : n*r^3 ≤ R.threshold r n) :
    Implements (Twin.code (certain ℚ r n)) r n (budget R.commonCost R.exponent n r) (96010*n*r^3) := by
  apply (Uniform.small h.pos h.len).enlarge _ le_rfl
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 96010 hs).trans_eq (by unfold threshold budget commonCost; ring)

theorem hard (h : Domain r n) (hs : ¬ n*r^3 ≤ R.threshold r n)
    (B : Book r (Dummy.size r n) (width R.N n) (loss R.N r n) (budget R.initial R.degree n r))
    (hd : d.Prime) (hlt : width R.N n < d) (hh : d ≤ 2*width R.N n) :
    Implements (Twin.code (R.attemptProgram ℚ h B hd)) r n (budget R.commonCost R.exponent n r)
      (96010*n*r^3) := by
  have ht : budget R.coefficient R.exponent n r ≤ R.threshold r n :=
    more h.pos (Nat.le_add_right ..) le_rfl
  apply (R.thickSolver h B hd hlt hh).enlarge
  · exact ht.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 96010)).trans_eq
      (by unfold threshold budget commonCost; ring))
  · ring_nf at hs ⊢; omega

end Resources
end WLMI.Epilogue
end
