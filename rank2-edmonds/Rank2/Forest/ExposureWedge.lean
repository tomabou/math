import Rank2.Forest.ExposurePivot

/-! A common neighbor fixes both diagonal ratios and the sum
of the two off-diagonal entries on a hidden pair. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


namespace Wedge
variable (h : Wedge W u x r) (hw : Standard W)
include h hw

theorem scaled : H W x r * sigma W u x r = P W u x - R W x r := by
  have e := Rank2.Prime.eq_two h.a h.linear
  rw [hw.swap x r,←hw.reverse h.b] at e
  linear_combination e

theorem upper :
    Q W u x + Q W x r - Q W u r =
      sigma W u x r * (P W u r - P W x r) := by
  have e := h.firstQ
  rw [third,hw.opposite h.b,hw.reverse (hw.back h.b)] at e
  linear_combination e

theorem lower :
    Q W x u + Q W u r - Q W x r =
      sigma W x u r * (P W x r - P W u r) := by
  have e := h.reverseQ
  rw [third,hw.opposite h.a,hw.reverse (hw.back h.a)] at e
  linear_combination e

theorem total :
    H W x r * (Q W u x + Q W x u) =
      -gap W x u * (P W u r - P W x r) := by
  unfold gap
  linear_combination H W x r * h.upper hw + H W x r * h.lower hw +
    (P W u r - P W x r) * h.scaled hw -
    (P W u r - P W x r) * Rank2.Prime.scale_sigma h.b u

theorem adjugate 
    (hu : gap W u x = 0) (hx : gap W x u = 0) :
    W x u = (W u x).adjugate := by
  have hq := h.total hw
  rw [hx,neg_zero,zero_mul] at hq
  have e := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hq).resolve_left h.b)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  · exact (sub_eq_zero.mp hu).symm
  · exact e
  · exact hw.swap _ _
  · exact sub_eq_zero.mp hx

end Wedge
end Rank2.Expose

