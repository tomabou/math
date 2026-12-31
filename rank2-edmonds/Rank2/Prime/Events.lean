import Rank2.Prime.Chord
import Rank2.Prime.Prefix

/-! Prefix sums at the two endpoints of a chord. -/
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

def event (r : Fin m → K) (c : K) (v y : Fin m → K) (j : Fin m × Bool) :=
  if j.2 then r j.1 * v j.1 else c * y j.1 - r j.1 * v j.1

def base (r v : Fin m → K) := 1 - ∑ j, r j * v j

def pre (w : Fin m × Bool → ℕ) (r : Fin m → K) (c : K) (v y : Fin m → K) (n : ℕ) (j : Fin m) :=
  r j * (arc K w j n - 1) * v j + c * late K w j n * y j

def level (w : Fin m × Bool → ℕ) (r : Fin m → K) (c : K) (v y : Fin m → K) (n : ℕ) :=
  base r v + ∑ j, (if w j < n then event r c v y j else 0)

theorem level_eq (w : Fin m × Bool → ℕ) (r : Fin m → K) (c : K) (v y : Fin m → K)
    (n : ℕ) :
    level w r c v y n = 1 + ∑ j, pre w r c v y n j := by
  unfold level base
  rw [Fintype.sum_prod_type,sub_eq_add_neg,add_assoc,←Finset.sum_neg_distrib,
    ←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  by_cases h : w (j,true) < n <;> by_cases h' : w (j,false) < n <;>
    simp [event,pre,arc,late,earlier,left,right,h,h']
  ring

theorem at_left (hw : Naji.Word E w) (r d : Fin m → K) (c : K) (v y : Fin m → K)
    (i j : Fin m) :
    P (table w r d c) i j * v j + Q (table w r d c) i j * y j =
      pre w r c v y (left w i) j + if j = i then (d i + r i) * v i else 0 := by
  by_cases h : i = j
  · subst j
    simp [P,Q,diag,cell,pre,arc,late,earlier,not_lt.mpr (ordered hw i).le]
    ring
  rw [p h,q h,ite_eq_right (Ne.symm h),add_zero]
  rfl

theorem at_right (hw : Naji.Word E w) (r d : Fin m → K) (hc : c ≠ 0) (v y : Fin m → K)
    (i j : Fin m) :
    c * (H (table w r d c) i j * v j + R (table w r d c) i j * y j) -
      r i * (P (table w r d c) i j * v j + Q (table w r d c) i j * y j) =
      -r i * pre w r c v y (right w i) j +
        if j = i then d i * (c * y i - r i * v i) else 0 := by
  by_cases h : i = j
  · subst j
    simp [P,Q,H,R,diag,cell,pre,arc,late,earlier,ordered hw i]
    ring
  rw [p h,q h,bottom h,last h,ite_eq_right (Ne.symm h),add_zero,pre]
  field_simp
  ring

end Chord

end Rank2.Prime
