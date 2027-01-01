import FastLDMI.Blocking.Pipe.Scalar.Deposit

/-! DP7 scans only individual cells of a requested rectangle. The active-row bit gates every nonzero test. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

def flag (live : V → Bool) : List V → List K → Result Bool
  | [],_ => ⟨false,test1+produce 1⟩
  | _::_,[] => ⟨false,2*test1+produce 1⟩
  | i::is,x::xs =>
    let t := flag live is xs
    let b := live i && decide (x ≠ 0)
    ⟨b || t.value,2*readNode 2+fetch1+3*test1+callWith 3+t.cost+produce 1⟩

@[simp] theorem flag_value (live : V → Bool) (xs : List V) (a : V → K) :
    (flag live xs (xs.map a)).value = true ↔ ∃ i ∈ xs, live i = true ∧ a i ≠ 0 := by
  induction xs with
  | nil => simp [flag]
  | cons i xs ih => simp [flag,ih]

theorem flag_cost (live : V → Bool) (xs : List V) (ys : List K) :
    (flag live xs ys).cost ≤ 30*(xs.length+1) := by
  induction xs generalizing ys with
  | nil => simp only [flag];scalar_charges
  | cons i xs ih =>
    cases ys with
    | nil => simp only [flag];scalar_charges
    | cons y ys =>
      have z := ih ys
      simp only [flag,List.length_cons];scalar_charges

def tests (live : Fin n → Bool) (A : Table n K) (rows : List (Fin n)) (x : Fin n) :=
  rows.any fun i => live i && decide (A x i ≠ 0)

theorem detects (live : Fin n → Bool) (u : Buffer V W K) (a : Aperture n V W)
    (rs : List (Fin n)) (x : Fin n) :
    (flag live rs (response u (rs.map a.rows) (a.cols x))).value =
    tests live (matrix u a) rs x := by
  apply Bool.eq_iff_iff.mpr
  unfold response
  rw [List.map_map,flag_value]
  simp [tests,Function.comp_def,matrix]

def check (s : Processor) (b j : ℕ) (u : Buffer V W K) (a : Aperture n V W)
    (live : Fin n → Bool) (rs cs : List (Fin n)) :=
  let r := walk (fun i => Result.mk (a.rows i) (2*fetch1+produce 1)) rs
  let t := walk (fun i => Result.mk (a.cols i) (2*fetch1+produce 1)) cs
  let h := sample s b u r.value t.value
  let y := walk (flag live rs) h.value
  Result.mk y.value (callWith 2+r.cost+callWith 2+t.cost+callWith 5+h.cost+
    callWith 3+y.cost+produce 1)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
