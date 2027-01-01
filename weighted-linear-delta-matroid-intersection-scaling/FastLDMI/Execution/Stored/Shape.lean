import FastLDMI.Execution.Stored.Script

/-! # Exact cache dimensions from the three public input sizes -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

def points (n x y : ℕ) := 8 * labels n x y + 4

theorem point_length (i : ℕ) : (both (rows i) i).len = 8*i+4 := by
  rw [Axis.length_eq]
  simp only [Point,Axes,Term,Entry.Code.width,rows,Fintype.card_sum,Fintype.card_fin]
  omega

theorem columns_formula (n x y : ℕ) :
    columns (rows (labels n x y)) (labels n x y) = points n x y + 1 := by
  unfold columns points Entry.Code.width rows
  omega

theorem columns_affine (n x y : ℕ) :
    columns (rows (labels n x y)) (labels n x y) = 416*n + 400*x + 400*y + 845 := by
  rw [columns_formula]
  unfold points labels
  omega

theorem columns_bound (n x y : ℕ) :
    columns (rows (labels n x y)) (labels n x y) ≤ 845*(1+n+x+y) := by
  rw [columns_affine]
  omega

theorem slots_formula (n x y : ℕ) :
    slots n x y =
      points n x y * ((Nat.log2 (points n x y)+1) *
        (2*Cache.SizePlan.fan (Global.size (labels n x y)))) := by
  unfold slots Cache.SizePlan.room Depot.entries
  rw [Depot.register_length]
  let i := labels n x y
  have h : (both (rows i) i).indices.length = points n x y := point_length i
  change (both (rows i) i).indices.length * (((both (rows i) i).len.log2+1) *
    (2*Cache.SizePlan.fan (Global.size i))) = _
  rw [h,point_length]
  rfl

end
end FastLDMI.Saved
