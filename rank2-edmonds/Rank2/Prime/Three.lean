import Rank2.Prime.Ramp

/-! The second coefficient of a one-site displacement yields the upper-right entry equation on an induced two-edge path. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def third (W : Cells m K) (i j k : Fin m) :=
  Q W i j - Q W k j - Q W i k - sigma W i j k * (P W i k - R W k j)

theorem path_eq (W : Cells m K) (i j k l : Fin m) :
    path W i j k l =
      (H W i j * P W j k + R W i j * H W j k) * P W k l +
      (H W i j * Q W j k + R W i j * R W j k) * H W k l := by
  simp only [path,Matrix.mul_apply,Fin.sum_univ_two]
  rfl

theorem Standard.diag (hw : Standard W) (i : Fin m) : H W i i = 0 := hw.loop _
theorem Standard.zeroQ (hw : Standard W) (i : Fin m) : Q W i i = 0 := hw.clean _
theorem Standard.same (hw : Standard W) (i : Fin m) : P W i i = R W i i := hw.pivot _

theorem hidden_quad (hw : Standard W) (hn : H W i j = 0)
    (hi : Edge W i k) (hj : Edge W k j) :
    second W i j k k =
      H W i k * H W k j * third W i j k + (P W k k+R W k j) * first W i j k := by
  simp only [second,path_eq,first,third,hw.diag k,hw.zeroQ k,hw.same k,hn,hw.swap i k,hw.swap k j,
    hw.reverse (hw.back hi),hw.reverse hj,hw.reverse (hw.back hj),
    hw.opposite hi,hw.opposite hj]
  linear_combination H W k j * (P W i k - P W j k) * scale_sigma hi j

theorem eq_three (hw : Standard W) (hn : H W i j = 0)
    (hi : Edge W i k) (hj : Edge W k j)
    (hf : first W i j k = 0) (hs : second W i j k k = 0) : third W i j k = 0 := by
  rw [hidden_quad hw hn hi hj,hf,mul_zero,add_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero hi hj)

theorem Silent.third_zero (h : Silent W s) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hd : Locked W i j) (hu : Edge W i k) (hv : Edge W k j) :
    third W i j k = 0 :=
  eq_three h.standard (h.standard.absent hd) hu hv
    (h.first_zero hi hj hk hd) (h.second_zero hi hj hk hd)

end Rank2.Prime
