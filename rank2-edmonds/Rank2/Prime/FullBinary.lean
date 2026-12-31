import Rank2.Prime.OddShadow

/-! Two-value test for full tables after anchoring and centering. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}

def Roots (W : Cells m K) (p : Fin m → Fin m) (r : Fin m → K) :=
  ∀ i, gap W i (p i) = r i

theorem Roots.changed (h : Roots W p u) (hw : Standard W)
    (f g r : Fin m → K) : Roots (turn W f g r) p u := by
  intro i
  rw [hw.turn_gap]; exact h i

theorem Reduced.sums (hr : Reduced W p q) (h : Roots W p r) (hs : Spread W) : Sums W r := by
  have he : sumsAt W p = r := by
    funext i
    rw [sumsAt,←h i,gap,hr.col,zero_add,sub_zero]
  rw [←he]
  exact hs.sums hr.off

theorem Magnitude.division {c : K} (h : Magnitude W r c) (e : Edge W k i)
    (g : Edge W k j) : (H W k i * r j / H W k j) ^ 2 = r i ^ 2 := by
  rw [div_pow,div_eq_iff (pow_ne_zero 2 g)]
  apply mul_right_cancel₀ (pow_ne_zero 2 h.common)
  rw [←mul_pow,mul_right_comm (H W k i),mul_pow,h.on e,mul_assoc,←mul_pow (H W k j),h.on g]
  ring

theorem binary_odd {c : K} (hw : Standard W) (ht : (2:K) ≠ 0)
    (hr : Reduced W p q) (hm : Magnitude W r c) (hs : Sums W r) (hl : Slopes W r) :
    Binary W r := by
  intro i j hn
  by_cases e : Edge W i j
  · apply half_choices ht _ (hm.division e (hr.on i))
    have hh := hl e (hr.on i)
    rw [Slope,hr.row] at hh
    have he := hr.on i
    unfold Edge at he
    field_simp
    linear_combination hh
  have hf := hw.sym (show Far W i j from ⟨hn,not_not.mp e⟩)
  apply half_choices ht _ (hm.off hf)
  unfold gap
  field_simp
  linear_combination hs hf

end Rank2.Prime
