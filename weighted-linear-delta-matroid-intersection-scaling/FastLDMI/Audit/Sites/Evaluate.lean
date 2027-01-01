import FastLDMI.Audit.Sites.LocateMany

/-!
Expansion of the term surcharge in the multiple-source evaluator.
A physical read accesses the packed row, while a source index returns
the scalar zero. The per-node and per-list-cell charges add to the
`Work` formula without any auxiliary traversal to measure the trees.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
variable {A I : Type}

def valueAt (r : I → K) : Term (Idx A I) K → Measured K
  | .read i =>
    let x := Sum.elim (fun _ => 0) r (ofLex i)
    ⟨x,steps [.read,.jump,.read,.read,.read,.jump,.read]⟩
  | .mix a u b v =>
    let x := valueAt r u
    let y := valueAt r v
    ⟨a*x.result+b*y.result,
      steps [.read,.jump,.read,.read,.read,.read,.jump,.jump,.mul,.mul,.add,.read,.jump,.read]+
        x.time+y.time⟩

theorem valueAt_exact (r : I → K) (u : Term (Idx A I) K) :
    let y := u.compute (wide A r)
    valueAt r u = ⟨y.result,y.time+u.size*3⟩ := by
  induction u with
  | read i => rfl
  | mix a u b v i j =>
    simp only [valueAt,i,j,Term.compute,Term.size,steps,List.length_cons,List.length_nil]
    exact congrArg₂ Measured.mk rfl (by omega)

def values (r : I → K) : List (Dag.Label (Idx A I) K) → Measured (List K)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | u::l =>
    let x := valueAt r u.2.f
    let y := values r l
    ⟨x.result::y.result,steps [.read,.jump,.read,.read,.read,.read,.jump,.jump,.write,
      .write,.write,.read,.jump,.read]+x.time+y.time⟩

theorem values_exact (r : I → K) (l : List (Dag.Label (Idx A I) K)) :
    let y := evaluate (wide A r) l
    values r l = ⟨y.result,y.time+Dag.Work l*3⟩ := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [values,valueAt_exact,ih,evaluate,steps,List.length_cons,List.length_nil]
    rw [show Work (u::l) = u.2.f.size+1+Work l from rfl]
    exact congrArg₂ Measured.mk rfl (by omega)

def callWide (U : List (TF.Entry V K)) (W : List (Dag.Label (Idx A (Fin n)) K))
    (r : V → K) : Measured (List K) :=
  let x := fillRows n U r
  let y := values x.result W
  ⟨y.result,x.time+y.time+steps [.read,.read,.jump,.read,.read,.jump,.write,.write]⟩

omit [DecidableEq V] in
theorem callWide_exact (U : List (TF.Entry V K)) (W : List (Dag.Label (Idx A (Fin n)) K)) :
    callWide U W = queryRows U W := by
  funext r
  simp only [callWide,queryRows,values_exact,Nat.add_assoc]
  rfl

end FastLDMI.Audit.Sites
