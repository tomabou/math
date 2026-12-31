import Rank2.Prime.Rich

/-! Moving the center of a triangle needs four sites, including the separating nonneighbor. -/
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
namespace Numeric
open Rank2.Internal.Cut (src snk)
open Bridge
variable {y z : K} {T : Mid m K}

open Pulse

theorem neighbor_swap (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (hl : s l = true) (hf : Full W)
    (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) (t : Edge W i l)
    (a : Far W k l) (b : Far W j l) :
    H W i k * P W l j = correction W i j k + H W i j * P W l k ∧
    H W i k * R W j l = correction W i j k + H W i j * R W k l := by
  have h := hw.standard
  have α := locked h hf a
  have β := locked h hf b
  obtain ⟨α',β'⟩ := hw.components hl hk hj α.symm (h.noEdge b.2) (h.back g)
  have t₁ := hw.first_zero hl hk hi α.symm (k := i)
  have t₂ := hw.first_zero hl hj hi β.symm (k := i)
  have t₃ := hw.first_zero hk hl hi α (k := i)
  have t₄ := hw.first_zero hj hl hi β (k := i)
  simp only [Rank2.Prime.first,α',β',h.swap i j,h.swap i k,h.swap i l,
    h.reverse (h.back e),h.reverse (h.back f)] at t₁ t₂ t₃ t₄
  constructor <;> unfold correction <;> apply mul_left_cancel₀ t
  · linear_combination H W i k * t₂ - H W i j * t₁
  · linear_combination H W i j * t₃ - H W i k * t₄

theorem swap (hh : Pulse.Id W i k j l) (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (hl : s l = true) (hf : Full W)
    (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) (t : Edge W i l)
    (a : Far W k l) (b : Far W j l) : Pulse.Id W i j k l := by
  obtain ⟨t₁,t₂⟩ := neighbor_swap hw hi hj hk hl hf e f g t a b
  have h₁ := hh.fst
  rw [linear_swap hw.standard e f,mul_add,t₁,t₂] at h₁
  have h₂ := hh.snd
  have hl : linear W i j k = H W i j * (P W l k + R W k l) := by linear_combination h₁
  refine ⟨hl,?_⟩
  apply mul_left_cancel₀ e
  have hq := quad_swap hw.standard e f g
  rw [h₂,←mul_assoc,←mul_assoc, mul_right_comm (H W i k) (H W i k),mul_assoc _ _ (R W j l),
    t₁,t₂,hl] at hq
  linear_combination -hq


end Numeric

end Rank2.Prime
