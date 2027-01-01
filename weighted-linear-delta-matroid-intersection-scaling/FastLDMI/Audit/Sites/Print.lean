import FastLDMI.Audit.Sites.Descriptor

/-!
Only the representation of the three output handles changes. Each new
label retains the head of its zone list and a cached length. The residue
gets the same representation. There is no pass over the labels after
`table` to recover their lists.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

def emit (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K) (y : Fin n → K)
    (i : Fin n) : Measured (Label V K) :=
  let w := table n (fun j =>
    ⟨(if R.mode i = .pin then Star.unitVec K i else y) j,
      steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write]⟩)
  let t := table n (fun j =>
    ⟨decide (R.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
  let z := keep p t.result
  let e := scatter p w.result (List.finRange n)
  ⟨⟨z.result,p i,e.result⟩,w.time+t.time+z.time+e.time+steps [.read,.read,.jump,.read,
    .jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩

def emitAll (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K) (y : Fin n → K) :
    Measured (Chart V K n) :=
  let v := mark R
  let t := table n (fun j =>
    ⟨decide (R.tag j ∉ v.result),steps [.read,.read,.read,.jump,.write]⟩)
  let l := table n (emit p R y)
  let s := keep p t.result
  ⟨⟨l.result,v.result,s.result⟩,v.time+t.time+l.time+s.time+
    steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩


theorem emit_exact (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K)
    (y : Fin n → K) (i : Fin n) :
    (emit p R y i).result.site = (printSite p R y i).result ∧
    (emit p R y i).time = (printSite p R y i).time := ⟨rfl,rfl⟩

theorem emitAll_exact (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K)
    (y : Fin n → K) :
    (emitAll p R y).result.view = (report p R y).result ∧
    (emitAll p R y).time = (report p R y).time := by
  constructor
  · simp only [emitAll,Chart.view,report,table_result]
    rfl
  simp only [emitAll,report,table_time]
  rfl

theorem emit_ready (d : Axis V) (s : Finset V)
    (R : FastLDMI.Scan.State (Fin (order d s).length) K)
    (y : Fin (order d s).length → K) (i : Fin (order d s).length) :
    Ready d (emit (point d s) R y i).result.rows := by
  unfold emit
  exact keep_ready d s _

theorem emitAll_ok (d : Axis V) (s : Finset V)
    (R : FastLDMI.Scan.State (Fin (order d s).length) K)
    (y : Fin (order d s).length → K) :
    (emitAll (point d s) R y).result.OK d := by
  constructor
  · intro i
    simp only [emitAll,table_result]
    exact emit_ready d s R y i
  exact keep_ready d s _

end FastLDMI.Audit.Sites
