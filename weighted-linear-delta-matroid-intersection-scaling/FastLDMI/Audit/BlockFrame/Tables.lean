import FastLDMI.Audit.BlockFrame.Kernels
import FastLDMI.Audit.BlockFrame.Walk

/-! Nested scans. Each row has four or six setup operations and one store. The two tables are evaluated in sequence and returned through a pair of references. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

variable [Field K] [DecidableEq U] [DecidableEq W]
  (B : Matrix (Axes T I) (Axes T I) K)

def cells (p : Kernel T I U W) (v : Index W) (i : U) :=
  scan 0 (fun j => cell B (request p i j)) v

def openRow (p : Kernel T I U W) : List (Step (Axes T I) K) :=
  if squareBlock p then [.load,.load,.load,.jump]
  else [.load,.load,.load,.load,.load,.jump]

def row (p : Kernel T I U W) (v : Index W) (i : U) :
    Run (Axes T I) K (W → K) :=
  let f := (cells B p v i).out
  ⟨f.value,openRow p ++ f.trace ++ [.store]⟩

def table (a : Index U) (p : Kernel T I U W) (v : Index W) :=
  scan (fun _ => (0:K)) (row B p v) a

/-- Store five arguments, call each of the two scans once and return
their two pointers. The result does not perform another traversal. -/
def blocks (a : Index U) (v : Index W) (e : Kernel T I U U) (r : Kernel T I U W) :
    Run (Axes T I) K (Matrix U U K × Matrix U W K) :=
  let x := (table B a e a).out
  let y := (table B a r v).out
  ⟨(Matrix.of x.value,Matrix.of y.value),
    [.store,.store,.store,.store,.store,.load,.load,.load,.load,.jump] ++ x.trace ++
    [.load,.load,.load,.load,.jump] ++ y.trace ++ [.load,.load,.store,.store,.store]⟩

omit [DecidableEq U] in
theorem cells_written (p : Kernel T I U W) (v : Index W) (i : U) :
    (cells B p v i).writes.Nodup ∧ ∀ j, j ∈ (cells B p v i).writes :=
  full _ _ v

theorem rows_written (a : Index U) (p : Kernel T I U W) (v : Index W) :
    (table B a p v).writes.Nodup ∧ ∀ i, i ∈ (table B a p v).writes :=
  full _ _ a

omit [DecidableEq U] in
theorem row_result (p : Kernel T I U W) (v : Index W) (i : U) :
    let y := v.fill 0 (fun j => (cell B (request p i j)).result)
    (row B p v i).result =
      ⟨y.value,if squareBlock p then 1+1+3+y.cost else y.cost+7⟩ := by
  dsimp only
  rw [← scan_result]
  unfold row cells openRow
  split <;> simp only [Run.result,List.length_append,List.length_cons,List.length_nil]
    <;> exact congrArg (MM.Result.mk _) (by omega)

theorem square_result (a : Index U) (p : Kernel T I U U) (h : squareBlock p = true) :
    (table B a p a).out.result =
      a.table (fun i j => (cell B (request p i j)).result) := by
  unfold table Index.table
  rw [scan_result]
  simp only [row_result,h,if_true]

theorem side_result (a : Index U) (p : Kernel T I U W) (v : Index W)
    (h : squareBlock p = false) :
    (table B a p v).out.result =
      a.fill (fun _ => (0:K)) (fun i =>
        let f := v.fill 0 (fun j => (cell B (request p i j)).result)
        ⟨f.value,f.cost+7⟩) := by
  unfold table
  rw [scan_result]
  simp only [row_result,h,Bool.false_eq_true,if_false]

theorem blocks_result (a : Index U) (v : Index W)
    (e : Kernel T I U U) (r : Kernel T I U W) :
    let x := (table B a e a).out.result
    let y := (table B a r v).out.result
    (blocks B a v e r).result = ⟨(Matrix.of x.value,Matrix.of y.value),x.cost+y.cost+20⟩ := by
  simp only [blocks,Run.result,List.length_append,List.length_cons,List.length_nil]
  exact congrArg (MM.Result.mk _) (by omega)

end
end FastLDMI.Audit.BlockFrame
