import Rank2.Internal.BankSolver

/-! The persistent overhead is a single logarithmic factor of total
work. The two different dimension exponents can be enlarged separately
by taking a small power of the maximum of the two terms. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank
open Rank2.Assembly
variable {δ ε D : ℝ} {n p m w : ℕ} {full : Bool}

theorem small_power (h : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → (fee t:ℝ) ≤ C*(t:ℝ)^δ := by
  let u := (2:ℝ)^δ-1
  have hu : 0 < u := sub_pos.mpr (Real.one_lt_rpow (by norm_num) h)
  refine ⟨16 + 12/u,by positivity,fun t ht => ?_⟩
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp := Real.one_le_rpow ht' h.le
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr ht).ne'
  have hb : (1:ℝ) + k*u ≤ (t:ℝ)^δ := by
    apply (one_add_mul_le_pow (by linarith : -2 ≤ u) k).trans
    rw [show 1+u = (2:ℝ)^δ by unfold u; ring,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm δ,Real.rpow_natCast_mul
        (by norm_num)]
    apply Real.rpow_le_rpow (by positivity) _ h.le
    exact_mod_cast (Nat.lt_size.mp (show k < t.size by omega))
  unfold fee
  rw [hk]
  push_cast
  rw [add_mul,div_mul_eq_mul_div]
  have hk' : 12*(k:ℝ) ≤ 12*(t:ℝ)^δ/u := (le_div_iff₀ hu).mpr (by linarith)
  linarith

def slack (ε : ℝ) := ε/(10+ε)

theorem slack_pos (h : 0 < ε) : 0 < slack ε := by unfold slack; positivity

theorem change_power (h : 0 < ε) {x u : ℝ} (hx : 1 ≤ x) (hu : u ≤ 7/2) :
    (x^(u+ε/2))^(slack ε+1) ≤ x^(u+ε) := by
  rw [← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  unfold slack
  field_simp
  nlinarith

def upper (n p m : ℕ) (full : Bool) (ε : ℝ) :=
  (extent n p m:ℝ)^(9/4+ε)+(width m:ℝ)^(exponent full ε)

theorem grow (h : 0 < ε) (hD : 0 < D)
    (hw : (w:ℝ) ≤ D*upper n p m full (ε/2)) :
    (total n p m w:ℝ)^(slack ε+1) ≤
      (2*(D+50))^(slack ε+1)*upper n p m full ε := by
  have hn : (1:ℝ) ≤ extent n p m := by
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have hm := width_one m
  let x := (extent n p m:ℝ)^(9/4+ε/2)
  let y := (width m:ℝ)^(exponent full (ε/2))
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : (extent n p m:ℝ)^2 ≤ x := by
    simpa [x] using Real.rpow_le_rpow_of_exponent_le hn
      (by linarith : (2:ℝ) ≤ 9/4+ε/2)
  have ht : (total n p m w:ℝ) ≤ 2*(D+50)*max x y := by
    unfold total
    push_cast
    change (w:ℝ) ≤ D*(x+y) at hw
    have hk : x+y ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
    linarith [mul_le_mul_of_nonneg_left hk hD.le,le_max_left x y]
  have he := slack_pos h
  apply (Real.rpow_le_rpow (by positivity) ht (by linarith : 0 ≤ slack ε+1)).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold upper
  rcases le_total x y with hxy|hyx
  · rw [max_eq_right hxy]
    apply le_add_of_nonneg_of_le (by positivity)
    apply change_power h hm
    split <;> norm_num
  rw [max_eq_left hyx]
  exact le_add_of_le_of_nonneg (change_power h hn (by norm_num)) (by positivity)

end Rank2.Bank
