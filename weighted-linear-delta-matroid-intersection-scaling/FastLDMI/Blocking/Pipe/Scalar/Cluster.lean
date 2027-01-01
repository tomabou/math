import FastLDMI.Blocking.Pipe.Scalar.Scatter

/-! Materializing class closures by scatter, membership tests and two sweeps. Overwriting the forecast needs no scan inside a scan. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable (K : Type) [Field K] [DecidableEq K]

open MM (Result)
variable [Fintype I]

def selectMask (d : Axis I) : Code K (100*(d.len+1))
    (fun x : Finset I × (I → I) × Finset I =>
      x.1.filter (fun i => x.2.1 i ∈ x.2.2)) := by
  let q := Code.input K ((Finset I × (I → I) × Finset I) × I)
  let h := q.first.first.mem d q.last
  let p := q.first.last.last.mem d (q.first.last.first.atIdx d q.last)
  refine Code.asFunction (Code.cap (Code.mask d (h.conj p)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;ext;simp

def collect (o : Arms.Dag.Order I) (T : Finset I) (φ : I → I) (U : Finset I) :=
  let a := imageLoop K o.axis φ U
  let b := invoke (selectMask K o.axis) (T,φ,a.value)
  Result.mk b.value (a.cost+1+4+b.cost+1)

def merge (o : Arms.Dag.Order I) (T : Finset I) (φ : I → I) (U : Finset I) :=
  let a := collect K o T φ U
  let b := invoke (repaintCode K o.axis) ((o.key,a.value),φ)
  Result.mk b.value (a.cost+1+4+b.cost+1)

@[simp] theorem collect_value :
    (collect K o T φ U).value = cluster T φ U := by simp [collect,cluster]

theorem collect_time :
    (collect K o T φ U).cost ≤ 130*(o.axis.len+1) := by
  have x := invoke_time (selectMask K o.axis) (T,φ,(imageLoop K o.axis φ U).value)
  have y := imageLoop_time (K:=K) (φ:=φ) (U:=U) o.axis
  unfold collect
  dsimp only
  omega

@[simp] theorem merge_value :
    (merge K o T φ U).value = over T φ U := by simp [merge,over,fresh_eq]

theorem merge_time :
    (merge K o T φ U).cost ≤ 540*(o.axis.len+1) := by
  have x := invoke_time (repaintCode K o.axis) ((o.key,(collect K o T φ U).value),φ)
  have y := collect_time (o:=o) (φ:=φ) (T:=T) (U:=U) K
  unfold merge
  dsimp only
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
