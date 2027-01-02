import NR15.Tier.XtPaired
import NR53.InitLabPeriodDualKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
namespace Shadow
variable {F : Type} [Field F] [DecidableEq F] {n p j l t r T : ℕ}
  {I : Type*} {B : I → ℝ}


open Pencil Uncut

def copy (x : Pencil F) : Pencil F := ((x.1.1,fun i => thinPile (x.stack i)),x.2)

theorem thin_new (a : Pencil F) (b : Bool) (i : ℕ) :
    newPile (copy a) b i = thinPile (a.newPile b i) := by
  rw [newPile,newPile]
  change (if a.flag b i then _ else _) = _
  split <;> rfl

theorem copied (a : Pencil F) (u : ℕ) (b : Bool) (R : ℕ) :
    used (copy a) u b R = copy (used a u b R) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change tab (blankPile F) a.dims.1 ((copy (capped a u)).newPile b) =
    fun i => thinPile (tab (blankPile F) a.dims.1 ((capped a u).newPile b) i)
  funext i
  simp only [tab]
  split
  · exact thin_new _ _ _
  rfl

theorem descended (T : ℕ) (z : Cabinet F) (v : Grid F) (R : ℕ) :
    descend T (thin z) v R = (copy (descend T z v R).1,(descend T z v R).2) := by
  induction R with
  | zero => rfl
  | succ k ih =>
    change move T k (descend T (thin z) v k) =
      (copy (move T k (descend T z v k)).1,(move T k (descend T z v k)).2)
    rw [ih]
    exact Prod.ext (copied _ _ _ _) rfl

theorem desk (T : ℕ) (z : Cabinet F) (v : Grid F) (R : ℕ) :
    (descend T (thin z) v R).1.cabinet = thin (descend T z v R).1.cabinet := by
  rw [descended];rfl

theorem lower (a : I → (Cabinet F × Grid F) × ℕ) :
    Paid F (fun i => ((thin (a i).1.1,(a i).1.2),(a i).2))
      (fun i => thin (descend (a i).2 (a i).1.1 (a i).1.2 (6*(a i).2)).1.cabinet)
      (fun i => lowerCost (Repair.printed (a i).1.1).1.1
         (Repair.printed (a i).1.1).1.2 (a i).2) := by
  let y := fun i => ((thin (a i).1.1,(a i).1.2),(a i).2)
  have g := (Veil.paid_descend y).fst
  have b : Budget (fun i => lowerCost (Repair.printed (y i).1.1).1.1
        (Repair.printed (y i).1.1).1.2 (y i).2) := by
    intro i
    exact one_le_mul_of_one_le_of_one_le (by simp) (Pencil.turn_pos ..)
  have u : Fixed F (fun x : Pencil F => x.cabinet) := by circuit
  exact (g.thenFixed u b).congr (fun _ => desk ..)

end Shadow
end NR53.Repair.Actual.Middle.Veil

