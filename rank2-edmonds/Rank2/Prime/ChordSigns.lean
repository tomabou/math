import Rank2.Prime.Sign
import Rank2.Prime.ChordSound

/-! The directed signs and the diagonal differences of a chord table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Chord
open scoped Classical
variable {m : ℕ} {K : Type} [Field K] {w : Fin m × Bool → ℕ}
    {E : Fin m → Fin m → Prop} {r d x v y : Fin m → K} {c : K}
    {i j k l : Fin m} {W : Cells m K}

theorem arc_eq (K : Type) [Field K] (hw : Naji.Word E w) {t : ℕ} (h : t ≠ right w i) :
    arc K w i t = digit K (Naji.span (left w i) (right w i) t) := by
  have hi := ordered hw i
  rw [Naji.span_linear hi h,digit]
  simp only [arc,late,earlier,Naji.test_one]
  split_ifs <;> first | omega | ring

theorem arc_left (K : Type) [Field K] (hw : Naji.Word E w) (i j : Fin m) :
    arc K w i (left w j) = digit K (labels w i j) :=
  arc_eq K hw (hw.diagram.apart j i)

theorem arc_right (K : Type) [Field K] (hw : Naji.Word E w) (hn : i ≠ j) (h : ¬E i j) :
    arc K w i (right w j) = digit K (labels w i j) := by
  rw [arc_eq K hw (t := right w j) (hw.diagram.right.ne hn.symm)]
  exact congrArg (digit K) (hw.diagram.far hn h)

theorem arc_cross (K : Type) [Field K] (hw : Naji.Word E w) (e : E i j) :
    arc K w i (right w j) = digit K (labels w j i) := by
  rw [arc_eq K hw (t := right w j) (hw.diagram.right.ne (hw.diagram.ne e).symm)]
  apply congrArg (digit K)
  have ht : labels w i j - labels w j i = 1 := hw.diagram.edge e
  exact (hw.diagram.close e).trans (by
    change labels w i j - 1 = labels w j i
    rw [←ht,sub_sub_cancel])

theorem step_back (K : Type) [Field K] (hw : Naji.Word E w) (hn : i ≠ j) :
    late K w j (left w i) - late K w j (right w i) = -arc K w i (right w j) := by
  have hi := ordered hw i
  have h₁ : left w i ≠ right w j := hw.diagram.apart i j
  have h₂ : right w i ≠ right w j := hw.diagram.right.ne hn
  simp only [arc,late,earlier]
  split_ifs <;> first | omega | ring

theorem p_eq (hw : Naji.Word E w) (h : i ≠ j) :
    P (table w r d c) i j = r j * (digit K (labels w j i) - 1) := by
  rw [p h,arc_left K hw]

theorem pair (K : Type) [Field K] (hw : Naji.Word E w) (e : E i j) :
    digit K (labels w j i) + digit K (labels w i j) = 1 :=
  digit_pair (Ne.symm (Naji.bit_ne.mp (hw.diagram.edge e)))

theorem edge_eq (hw : Naji.Word E w) (e : E i j) :
    H (table w r d c) i j = (r i * r j / c) * sign K (labels w i j) := by
  rw [bottom (hw.diagram.ne e),arc_left K hw,arc_cross K hw (hw.diagram.symm e),sign]
  linear_combination (r i * r j / c) * pair K hw e

theorem far_eq (hw : Naji.Word E w) (hn : i ≠ j) (h : ¬E i j) :
    H (table w r d c) i j = 0 := by
  rw [bottom hn,arc_left K hw,arc_right K hw hn.symm (mt hw.diagram.symm h),sub_self,mul_zero]

theorem edge_gap (hw : Naji.Word E w) (e : E i j) :
    gap (table w r d c) i j = 0 := by
  rw [gap,last (hw.diagram.ne e),step_back K hw (hw.diagram.ne e),arc_cross K hw e,
    p_eq hw (hw.diagram.ne e).symm]
  linear_combination -r i * pair K hw e

theorem far_gap (hw : Naji.Word E w) (hn : i ≠ j) (h : ¬E i j) :
    gap (table w r d c) i j = r i * sign K (labels w i j) := by
  rw [gap,last hn,step_back K hw hn,arc_right K hw hn h,p_eq hw hn.symm,sign]
  ring

end Chord

end Rank2.Prime
