import FastLDMI.Blocking.Pipe.Scalar.MaskedBatch

/-! Materialization of a numeric column as an indexed array, including a length check and a total default case. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

def castTable (n : ℕ) (xs : List K) :=
  let q := lengthRun xs
  if h : q.value = n then
    let u := pack xs
    Result.mk (fun i : Fin n => u.value (Fin.cast (h.symm.trans (length_value xs)) i))
      (callWith 1+q.cost+test1+callWith 1+u.cost+produce 1)
  else
    let t := tabulate (Bound.given n) fun _ => Result.mk (0 : K) fetch1
    Result.mk t.value (callWith 1+q.cost+test1+callWith 1+t.cost+produce 1)

theorem castTable_value (v : Fin n → K) : (castTable n (List.ofFn v)).value = v := by
  simp only [castTable]
  split
  next h =>
    funext i
    simp [pack_value,List.get_eq_getElem]
  next h => simp at h

theorem castTable_cost (n : ℕ) (xs : List K) (e : xs.length = n) :
    (castTable n xs).cost ≤ 80*(n+1) := by
  have h := length_time xs
  have t := pack_cost xs
  simp only [castTable]
  split
  · scalar_charges
  next f => simp [e] at f

structure Aperture (n : ℕ) (V W : Type) where
  rows : Fin n → Port V
  cols : Fin n → Query W

def matrix (u : Buffer V W K) (a : Aperture n V W) (j i : Fin n) :=
  cell u (a.rows i) (a.cols j)

def labels (v : Fin n → X) := walk (fun i => Result.mk (v i) (fetch1+produce 1)) (List.finRange n)
@[simp] theorem labels_value (v : Fin n → X) : (labels v).value = List.ofFn v := by
  simp only [labels,walk_value,List.ofFn_eq_map]

theorem labels_cost (v : Fin n → X) : (labels v).cost ≤ n*32+5 := by
  have h := walk_cost (fun i => Result.mk (v i) (fetch1+produce 1))
    (List.finRange n) (n:=7) (by intro i _;scalar_charges)
  simpa only [List.length_finRange] using h

def fetch (s : Processor) (b batch : ℕ) (u : Buffer V W K) (a : Aperture n V W) 
    (ids : List (Fin n)) :=
  let r := labels a.rows
  let t := walk (fun i => Result.mk (a.cols i) (2*fetch1+produce 1)) ids
  let h := batches batch (sample s b u r.value) t.value
  let y := walk (castTable n) h.value
  Result.mk y.value (fetch1+callWith 1+r.cost+callWith 2+t.cost+callWith 3+h.cost+
    callWith 2+y.cost+produce 1)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
