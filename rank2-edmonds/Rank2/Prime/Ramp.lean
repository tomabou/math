import Rank2.Prime.Silent

/-! One-site conditions on a nonedge. These include both the cubic test and the separate constraints on the two diagonal entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def sigma (W : Cells m K) (i j k : Fin m) := (R W i j - R W i k) / H W i k

theorem scale_sigma (he : Edge W i k) (j : Fin m) :
    H W i k * sigma W i j k = R W i j - R W i k := mul_div_cancel₀ _ he

theorem eq_two (he : Edge W i k) (hf : first W i j k = 0) :
    P W k j-P W i j = sigma W i j k * H W k j := by
  apply mul_left_cancel₀ he
  rw [←mul_assoc,scale_sigma he]
  unfold first at hf
  linear_combination hf

theorem invariant_P (he : Edge W i k) (hn : H W k j = 0) (hf : first W i j k = 0) :
    P W k j = P W i j := by
  apply sub_eq_zero.mp
  rw [eq_two he hf,hn,mul_zero]

theorem invariant_R (he : Edge W k j) (hn : H W i k = 0) (hf : first W i j k = 0) :
    R W i k = R W i j := by
  unfold first at hf
  rw [hn,zero_mul,zero_add] at hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left he)

def angle (W : Cells m K) (i j k : Fin m) :=
  H W i k * gap W j i + H W j k * gap W i j

theorem Silent.angle_zero (h : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (hn : H W i j = 0) (hu : Edge W i k) (hv : Edge W j k) : angle W i j k = 0 := by
  have hs := h.standard
  have e := h.sum_zero hi hj hk hn
  rw [first,first,hs.swap j k,hs.swap i k,hs.reverse hu,hs.reverse hv] at e
  unfold angle gap
  linear_combination e

theorem Silent.line_eq (h : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (hn : H W i j = 0) (hn' : H W i k = 0) (he : Edge W j k) :
    gap W i j = gap W i k := by
  have hs := h.standard
  have e := h.sum_zero hi hj hk hn
  rw [first,first,hs.noEdge hn',hn',hs.swap j k] at e
  apply mul_left_cancel₀ he
  unfold gap
  linear_combination e

theorem Silent.components (h : Silent W s)
    (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (hd : Locked W i j) (hn : H W i k = 0) (he : Edge W j k) :
    P W j i = P W k i ∧ R W i j = R W i k := by
  exact ⟨(invariant_P he (h.standard.noEdge hn) (h.first_zero hj hi hk hd.symm)).symm,
    (invariant_R (h.standard.back he) hn (h.first_zero hi hj hk hd)).symm⟩

end Rank2.Prime
