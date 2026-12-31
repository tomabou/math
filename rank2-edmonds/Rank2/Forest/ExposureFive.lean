import Rank2.Forest.ExposureNeighbors

/-! At a common neighbor of three leaves the remaining pivot
equations follow from one vanishing defect derivative. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


theorem five_diagonal (hw : Standard W) (a : Wedge W u x r)
    (hd : gap W x u ≠ 0) (ha : angle W u x r = 0)
    (hs : spread W x u t = 0) : sigma W u t r = sigma W x t r := by
  rw [sigma,sigma,div_eq_div_iff a.a a.b]
  have h := a.linear
  rw [first,hw.swap x r,←hw.reverse a.b] at h
  apply mul_left_cancel₀ hd
  unfold angle at ha
  unfold spread at hs
  linear_combination H W x r * hs - (R W x t - P W u x) * ha + gap W x u * h

theorem five_pivot (hw : Standard W) (a : Wedge W u x r)
    (hd : gap W x u ≠ 0) (ha : angle W u x r = 0)
    (hs : spread W x u t = 0)
    (b : Wedge W u t r) (c : Wedge W x t r)
    (hu : H W u t = 0) (hx : H W x t = 0)
    (h₁ : gap W u t = 0) (h₂ : gap W t u = 0)
    (h₃ : gap W x t = 0) (h₄ : gap W t x = 0) :
    FitsCells W x r u t := by
  have h := five_diagonal hw a hd ha hs
  have hp := Rank2.Prime.eq_two a.a b.linear
  rw [h,←Rank2.Prime.eq_two a.b c.linear] at hp
  have hq := b.firstQ
  have hq' := c.firstQ
  rw [third,h] at hq
  rw [third] at hq'
  have hk := Rank2.Prime.scale_sigma a.b t
  refine fitted hw a.b a.a (b.adjugate hw h₁ h₂) (c.adjugate hw h₃ h₄) ?_ ?_ ?_ ?_
  · rw [hu,hx,zero_mul,mul_zero]
  · rw [hx,mul_zero,sub_right_inj.mp hp,sub_self,zero_mul]
  · have hr := Rank2.Prime.scale_sigma a.a t
    rw [h] at hr
    linear_combination H W u r * hk - H W x r * hr
  · linear_combination H W x r * hq - H W x r * hq' + (P W u r - P W x r) * hk

end Rank2.Expose

