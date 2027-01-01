import FastLDMI.Audit.TrimRows.Cell
import FastLDMI.Audit.TrimRows.Scan

/-! Each row call loads the matrix and the row coordinate, fetches that row reference once, enters the column scan, then saves the completed output reference. These are the five operations of AxisPivot.table. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type}

variable [DecidableEq T] [DecidableEq I] [Field K]

def row (a : Axis (Axes T I)) (M : LDMI.Mat (Axes T I) K) (live : Finset T)
    (i : Axes T I) : Run T I (Axes T I → K) :=
  let line := M i
  let p := scan (.inner i) 0 (cell live i line) a
  ⟨p.value,[.load,.load,.access (.line i),.jump] ++ p.trace ++ [.save]⟩

theorem row_eq (a : Axis (Axes T I)) (M : LDMI.Mat (Axes T I) K) (live : Finset T)
    (i : Axes T I) :
    let y := Emit.fill a 0 (Cells.trim M live i)
    (row a M live i).result = ⟨y.value,1+1+3+y.cost⟩ := by
  have h := scan_result (.inner i) 0 (cell live i (M i)) a
  simp only [cell_eq] at h
  dsimp only
  rw [← h]
  simp only [row,Run.result,List.length_append,List.length_cons,List.length_nil]
  exact congrArg (MM.Result.mk _) (by omega)

theorem row_cost (a : Axis (Axes T I)) (M : LDMI.Mat (Axes T I) K) (live : Finset T)
    (i : Axes T I) :
    (row a M live i).trace.length = 13+14*a.len := by
  have z := scan_cost (.inner i) 0 (cell live i (M i)) (cell_cost live i (M i)) a
  simp only [row,List.length_append,List.length_cons,List.length_nil,z]
  omega

def rowAddresses (a : Axis (Axes T I)) (live : Finset T) (i : Axes T I) :=
  Access.line i :: (a.indices.flatMap (input live i) ++
    a.indices.reverse.map (Access.write i))

theorem row_order (a : Axis (Axes T I)) (M : LDMI.Mat (Axes T I) K) (live : Finset T)
    (i : Axes T I) : (row a M live i).addresses = rowAddresses a live i := by
  have h := scan_order (.inner i) 0 (cell live i (M i)) a
  simp only [reads] at h
  unfold Run.addresses at h
  simp only [row,Run.addresses,List.filterMap_append,List.filterMap_cons,Step.atCell,
    List.filterMap_nil,List.append_nil,h,rowAddresses]
  rfl

def materialize (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K) (live : Finset T) :
    Run T I (LDMI.Mat (Axes T I) K) :=
  let a := tt.sum (ii.sum ii)
  scan .outer (fun _ => (0:K)) (row a M live) a

theorem materialize_eq (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K)
    (live : Finset T) :
    (materialize tt ii M live).result = Fixed.materialize tt ii M live := by
  simp only [materialize,scan_result,row_eq,Fixed.materialize,AxisPivot.table]

def work (tt : Axis T) (ii : Axis I) :=
  let n := (tt.sum (ii.sum ii)).len
  8+(20+14*n)*n

theorem materialize_cost (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K)
    (live : Finset T) :
    (materialize tt ii M live).trace.length = work tt ii := by
  let a := tt.sum (ii.sum ii)
  exact (scan_cost .outer (fun _ => (0:K)) (row a M live) (row_cost a M live) a).trans
    (by unfold work; dsimp only [a]; ring)

theorem order (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K) (live : Finset T) :
    let a := tt.sum (ii.sum ii)
    (materialize tt ii M live).addresses =
      a.indices.flatMap (rowAddresses a live) ++ a.indices.reverse.map Access.publish := by
  simp only [materialize,scan_order,row_order]
  rfl

end
end FastLDMI.Audit.TrimRows
