import NR15.Flag.Fill
import NR15.Flag.RatioSlot

/-! Convert the list of corrections with transition ratios into
an interval number and a coefficient at every inherited position. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Cluster
open NR53 NR15.Run NR15.Root DNS Finset Numerical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {m n i j k : ℕ}


abbrev Input (F : Type) := (ℕ × Mem F) × ℕ × Mem ℕ × Mem F
abbrev Result (F : Type) := Stack × Mem ℕ × Mem F
abbrev Marked (F : Type) := Input F × Stack

def left (z : Marked F) :=
  scatter z.2.1 id (fun j => z.1.2.2.1 (z.2.2 j)) (fun _ => 0)

def right (z : Marked F) :=
  scatter z.2.1 id (fun j => z.1.2.2.1
    (if j+1 < z.2.1 then z.2.2 (j+1) - 1 else z.1.1.1 - 1)) (fun _ => 0)

def weights (z : Input F × Ratio.Row F) :=
  scatter z.1.1.1 z.1.2.2.1 (fun j => z.1.2.2.2 j / (z.2 j).2) (fun _ => 0)

def marks (z : Marked F) := Fill.slots z.2.1 (left z) (right z) z.1.2.1
def marked (x : Input F) : Marked F := (x, Ratio.index x.1.2 x.1.1)
def factors (x : Input F) := weights (x,Ratio.table x.1.2 x.1.1)
def output (x : Input F) : Result F := ((marked x).2,marks (marked x),factors x)

theorem at_left {z : Marked F} (u : j < z.2.1) :
    left z j = z.1.2.2.1 (z.2.2 j) :=
  scatter_on (dest:=id) u fun _ _ h => by rw [show j = _ from h]; rfl

theorem at_right {z : Marked F} (u : j < z.2.1) :
    right z j = z.1.2.2.1 (if j+1 < z.2.1 then z.2.2 (j+1) - 1 else z.1.1.1 - 1) :=
  scatter_on (dest:=id) u fun _ _ h => by rw [show j = _ from h]; rfl

theorem size {q : Mem F} : (Ratio.index q n).1 ≤ n := by
  let x := Ratio.index q n
  have h : Ratio.Sorted q n x := Ratio.sorted _ _
  have inc (j : ℕ) (u : j < x.1) : j ≤ x.2 j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (ih (by omega)).trans_lt (h.increasing _ u)
  change x.1 ≤ n
  by_contra! g
  exact (h.bounds _ g).not_ge (inc n g)

end NR15.Flag.Cluster
