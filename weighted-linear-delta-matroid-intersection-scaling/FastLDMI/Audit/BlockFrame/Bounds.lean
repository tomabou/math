import FastLDMI.Audit.BlockFrame.Tables

/-! The loops charge every write and every evaluation of the closed scalar program. These identities also hold when the selected terminal set is empty. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

variable [Field K] [DecidableEq U] [DecidableEq W]
  (B : Matrix (Axes T I) (Axes T I) K)

omit [DecidableEq U] in
theorem row_cost (p : Kernel T I U W) (v : Index W) (i : U) :
    (row B p v i).trace.length =
      (if squareBlock p then 13 else 15)+37*v.len := by
  have c := scan_cost 0 (fun j => cell B (request p i j))
    (n:=30) (fun _ => cell_cost B _) v
  simp only [row,cells,List.length_append,c,openRow]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem table_cost (a : Index U) (p : Kernel T I U W) (v : Index W) :
    (table B a p v).out.trace.length =
      8+(7+((if squareBlock p then 13 else 15)+37*v.len))*a.len :=
  scan_cost _ _ (row_cost B p v) a

def total (m n : ℕ) := 36+(42+37*(m+n))*m

theorem exact_cost (a : Index U) (v : Index W) (e : Kernel T I U U) (r : Kernel T I U W)
    (he : squareBlock e = true) (hr : squareBlock r = false) :
    (blocks B a v e r).trace.length = total a.len v.len := by
  simp only [blocks,List.length_append,List.length_nil,List.length_cons,table_cost,
    he,hr,if_true,Bool.false_eq_true,if_false,total]
  ring

end
end FastLDMI.Audit.BlockFrame
