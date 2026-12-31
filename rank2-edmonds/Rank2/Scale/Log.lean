import Rank2.Scale.Basic
/-! Uniform growth estimates for logarithms and label costs, including
the case m = 0. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


def ceiling (E m : ℕ) := stretch E * width m

theorem ceiling_ge (E m : ℕ) : 1 ≤ ceiling E m := by
  unfold ceiling stretch width
  exact Nat.mul_pos (by omega) (by omega)

theorem two_le (E m : ℕ) : width (2*m) ≤ ceiling E m := by
  unfold ceiling stretch width
  rw [add_mul];omega

theorem log_le {D : ℝ} (hl : ∀ j : ℕ, 0 < j → (Extension.logarithm j:ℝ) ≤ D*(j:ℝ)^δ)
    (hj : j ≤ ceiling E m) :
    (Nat.log 2 j:ℝ) ≤ D * (stretch E:ℝ)^δ * M^δ := by
  have ht := hl _ (ceiling_ge E m)
  unfold Extension.logarithm ceiling at ht
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),←mul_assoc] at ht
  apply le_trans _ ht
  exact_mod_cast (Nat.log_mono_right hj).trans (Nat.le_add_right _ 1)

theorem slot_slack (hδ : 0 < δ) (hk : 0 < k) (he : k^7 ≤ E*width m) :
    (width (slots k):ℝ)^δ ≤ (stretch E:ℝ)^δ * M^δ := by
  rw [←Real.mul_rpow (by positivity) (by positivity), ←Nat.cast_mul]
  exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (slots_le hk he)) hδ.le

theorem sort_le (hc : 0 < c.label) (hδ : 0 < δ)
    (hw : (w:ℝ) ≤ c.label*(width (2*m):ℝ)^(1+δ)) :
    (w:ℝ) ≤ (c.label*(stretch E:ℝ)^(1+δ))*M^δ*M := by
  have he := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (width (2*m):ℝ))
    (Nat.cast_le.mpr (two_le E m)) (show 0 ≤ 1+δ by linarith)
  have ht := hw.trans (mul_le_mul_of_nonneg_left he hc.le)
  unfold ceiling at ht
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add (by have : 0 < width m := by unfold width;omega
                      positivity : 0 < M) 1 δ,Real.rpow_one] at ht
  exact ht.trans_eq (by ring)

end Scale
end Rank2.Local.Improve

