import Rank2.Forest.ExposureWedge

/-! At two common neighbors a hidden defect forces the entire
two-by-two pivot identity in both directions. This argument uses
no generic choice of a point and works in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


theorem Wedge.compare (hw : Standard W) (a : Wedge W u x r) (b : Wedge W u x t)
    (hd : gap W x u ≠ 0) (hr : angle W u x r = 0) (ht : angle W u x t = 0) :
    FitsCells W x r u t := by
  have hh : H W u t * H W x r = H W u r * H W x t := by
    apply mul_left_cancel₀ hd
    unfold angle at hr ht
    linear_combination H W x r * ht - H W x t * hr
  have hp : (P W u t - P W x t) * H W x r = (P W u r - P W x r) * H W x t := by
    apply mul_left_cancel₀ hd
    linear_combination H W x r * b.total hw - H W x t * a.total hw
  refine fitted hw a.b a.a (Pulse.adj hw b.a) (Pulse.adj hw b.b) hh hp ?_ ?_
  · linear_combination - H W x r * Rank2.Prime.scale_sigma a.a x +
      H W x r * Rank2.Prime.scale_sigma b.a x +
      H W u r * a.scaled hw - H W u r * b.scaled hw - sigma W u x t * hh
  · linear_combination H W x r * a.upper hw - H W x r * b.upper hw +
      (P W u r - P W x r) * a.scaled hw - (P W u r - P W x r) * b.scaled hw -
      sigma W u x t * hp

theorem four (h : Silent W s) (hu : s u = true) (hx : s x = true)
    (hr : s r = true) (ht : s t = true) (hd : gap W x u ≠ 0)
    (eu : Edge W u r) (ex : Edge W x r) (fu : Edge W u t) (fx : Edge W x t) :
    FitsCells W x r u t := by
  have hd' : Locked W u x := h.standard.locked_iff.mpr (Or.inr hd)
  have hn := h.standard.absent hd'
  exact Wedge.compare h.standard (wedge h hu hx hr hd' eu ex)
    (wedge h hu hx ht hd' fu fx) hd
    (h.angle_zero hu hx hr hn eu ex) (h.angle_zero hu hx ht hn fu fx)

end Rank2.Expose

