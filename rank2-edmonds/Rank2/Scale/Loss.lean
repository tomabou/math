import Rank2.Scale.Log

/-! All uniform constants are chosen before the matrix dimensions. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


def factor (c : Pack) (δ D : ℝ) (E : ℕ) :=
  10 + E + c.read + c.update + c.solve + (stretch E:ℝ)^δ +
    D*(stretch E:ℝ)^δ + c.label*(stretch E:ℝ)^(1+δ)

theorem scale_uniform (E : ℕ) (hδ : 0 < δ)
    (hc : 0 < c.label ∧ 0 < c.read ∧ 0 < c.update) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m k w : ℕ), 0 < k → k^7 ≤ E*width m →
      (w:ℝ) ≤ c.label*(width (2*m):ℝ)^(1+δ) →
      Scale c δ m k w (C * (width m:ℝ)^δ) := by
  obtain ⟨D,hD,hl⟩ := Assembly.logarithmic hδ
  obtain ⟨hlb,hr,hu⟩ := hc
  let C := factor c δ D E
  let L := D*(stretch E:ℝ)^δ
  let A := c.label*(stretch E:ℝ)^(1+δ)
  have hL : 0 ≤ L := by unfold L;positivity
  have hA : 0 ≤ A := by unfold A;positivity
  have hS : 0 ≤ (stretch E:ℝ)^δ := by positivity
  have hC : 10+E+c.read+c.update+c.solve+(stretch E:ℝ)^δ+L+A = C := rfl
  have hj : 0 ≤ (E:ℝ) := by positivity
  have hg : 0 ≤ (c.solve:ℝ) := by positivity
  have h₀ : 1 ≤ C := by linarith
  have h₁ : (E:ℝ) ≤ C := by linarith
  have h₂ : 6+L ≤ C := by linarith
  have h₃ : A ≤ C := by linarith
  have h₄ : (stretch E:ℝ)^δ ≤ C := by linarith
  refine ⟨C,h₀,?_⟩
  intro i j y hk he hw
  have hM := Real.one_le_rpow (one i) hδ.le
  have hm : C ≤ C*(width i:ℝ)^δ := le_mul_of_one_le_right (by linarith) hM
  have hb : ∀ x, x ≤ ceiling E i → 6+(Nat.log 2 x:ℝ) ≤ C*(width i:ℝ)^δ := by
    intro x hx
    have hv := log_le hl hx
    have hv' := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (width i:ℝ)^δ by positivity)
    unfold L at hv'
    linarith only [hv,hv',hM]
  refine ⟨h₀.trans hm,hk,?_,?_,hr.le,hu.le,?_,?_,?_,?_,?_,?_⟩
  · have hx : (j:ℝ)^7 ≤ E*(width i:ℝ) := by exact_mod_cast he
    exact hx.trans (mul_le_mul_of_nonneg_right (h₁.trans hm) (by positivity))
  · exact (sort_le (E:=E) hlb hδ hw).trans (by
      unfold A at h₃
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity))
  · exact le_trans (by linarith : c.read ≤ C) hm
  · exact le_trans (by linarith : c.update ≤ C) hm
  · exact le_trans (by linarith : (c.solve:ℝ) ≤ C) hm
  · exact (add_le_add (by norm_num : (2:ℝ) ≤ 6) le_rfl).trans
      (hb _ ((Nat.le_add_left _ 1).trans (two_le E i)))
  · exact hb _ ((Nat.le_add_left _ 1).trans (slots_le hk he))
  exact (slot_slack hδ hk he).trans (mul_le_mul_of_nonneg_right h₄ (by positivity))

end Scale
end Rank2.Local.Improve

