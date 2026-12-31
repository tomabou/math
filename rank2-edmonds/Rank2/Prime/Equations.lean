import Rank2.Prime.Locked
import Rank2.Prime.Clean

/-! A nonedge with a nonzero defect remains absent to first and second order. The mixed coefficient is valid in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def H (W : Cells m K) (i j : Fin m) := W i j 1 0
def P (W : Cells m K) (i j : Fin m) := W i j 0 0
def Q (W : Cells m K) (i j : Fin m) := W i j 0 1
def R (W : Cells m K) (i j : Fin m) := W i j 1 1
def gap (W : Cells m K) (i j : Fin m) := R W i j - P W j i
def Edge (W : Cells m K) (i j : Fin m) := H W i j ≠ 0

theorem Standard.delta (hw : Standard W) (i : Fin m) : Internal.delta W i = 0 :=
  sub_eq_zero.mpr (hw.pivot i).symm

theorem Standard.defect_eq (hw : Standard W) (i j : Fin m) : defect W i j = gap W i j := by
  rw [defect,hw.delta,add_zero]
  rfl

theorem Standard.back (hw : Standard W) (he : Edge W i j) : Edge W j i := by
  unfold Edge H
  rw [hw.skew i j]
  exact neg_ne_zero.mpr he

theorem Standard.nogap (hw : Standard W) (he : Edge W i j) : gap W i j = 0 :=
  sub_eq_zero.mpr (hw.rev i j he)

theorem Standard.absent (hw : Standard W) (hd : Locked W i j) : H W i j = 0 := by
  by_contra he
  rcases hd with h|h
  · rw [hw.defect_eq] at h
    exact h (hw.nogap he)
  · rw [hw.defect_eq] at h
    exact h (hw.nogap (hw.back he))

def first (W : Cells m K) (i j k : Fin m) :=
  H W i k * (P W k j-P W i j) + H W k j * (R W i k-R W i j)

def path (W : Cells m K) (i j k l : Fin m) :=
  (W i j * W j k * W k l) 1 0

def second (W : Cells m K) (i j k l : Fin m) :=
  path W k l i j + path W k i l j + path W k i j l +
  path W i k l j + path W i k j l + path W i j k l

theorem linear_eq (hf : Framed a b s F G) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hw : Standard W) (he : cells F C G = W) (h : H W i j = 0) :
    linearTerm a C b i j (pin k) () () = first W i j k := by
  rw [linear_pin,hf.triple C hk hi hj,hf.triple C hi hk hj,hf.triple C hi hj hk,he]
  unfold H at h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,h,hw.skew i k,hw.skew k j,first,H,P,R]
  ring

theorem square_eq (hf : Framed a b s F G) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hl : s l = true) (he : cells F C G = W) :
    squareTerm a C b i j (pin k) (pin l) () () = second W i j k l := by
  rw [square_pin,hf.quadruple C hk hl hi hj,hf.quadruple C hk hi hl hj,
    hf.quadruple C hk hi hj hl,hf.quadruple C hi hk hl hj,hf.quadruple C hi hk hj hl,
    hf.quadruple C hi hj hk hl,he]
  rfl

theorem forced (hf : Framed a b s F G) (hv : Vanishes a C b s t) (hw : Standard W)
    (he : cells F C G = W) (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (hd : Locked W i j) : first W i j k = 0 ∧ second W i j k k = 0 := by
  have hl := locked_pin hf hv hi hj hk (he.symm ▸ hd)
  rw [linear_eq hf hi hj hk hw he (hw.absent hd),square_eq hf hi hj hk hk he] at hl
  exact hl

theorem forced_pair (hf : Framed a b s F G) (hv : Vanishes a C b s t)
    (he : cells F C G = W) (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (hl : s l = true) (hd : Locked W i j) :
    second W i j k l + second W i j l k = 0 := by
  have hu := locked_pair hf hv hi hj hk hl (he.symm ▸ hd)
  rw [square_eq hf hi hj hk hl he,square_eq hf hi hj hl hk he] at hu
  exact hu

end Rank2.Prime
