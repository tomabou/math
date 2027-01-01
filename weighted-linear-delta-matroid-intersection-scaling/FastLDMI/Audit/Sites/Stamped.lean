import FastLDMI.Audit.Sites.Member
import FastLDMI.Audit.Sites.Print

/-!
Attach the membership table while emitting each report. `z` models
the arbitrary prior contents in each fresh allocation. Reusing the
same value of `z` in different allocations imposes no condition on its
contents and does not require copying them.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse

theorem install_keys (z : Buffer V) (p : Fin n → V) (t : Fin n → Bool) :
    let r := Sparse.select z p t
    Indexed r.result ∧ r.result.rows = (keep p t).result ∧ r.time = (keep p t).time := by
  obtain ⟨a,b,c,e⟩ := keep_sparse z p t
  refine ⟨⟨a,fun i => ?_⟩,b,c⟩
  simp only [e,b,decide_eq_true_eq,List.mem_toFinset]

structure Index (V K : Type) (n : ℕ) where
  entries : Fin n → Card V K
  live : Finset (Fin n)
  extra : Entries V

def Index.chart (Q : Index V K n) : Chart V K n :=
  ⟨fun i => (Q.entries i).label,Q.live,Q.extra.rows⟩

def Index.Ok (Q : Index V K n) := (∀ i, Indexed (Q.entries i).keys) ∧ Indexed Q.extra

def cardAt (z : Buffer V) (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K)
    (y : Fin n → K) (i : Fin n) : Measured (Card V K) :=
  let w := table n (fun j =>
    ⟨(if R.mode i = .pin then Star.unitVec K i else y) j,
      steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write]⟩)
  let t := table n (fun j =>
    ⟨decide (R.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
  let a := Sparse.select z p t.result
  let e := scatter p w.result (List.finRange n)
  ⟨⟨a.result,p i,e.result⟩,w.time+t.time+a.time+e.time+steps [.read,.read,.jump,.read,
    .jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩

def cardTable (z : Buffer V) (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K)
    (y : Fin n → K) : Measured (Index V K n) :=
  let v := mark R
  let t := table n (fun j =>
    ⟨decide (R.tag j ∉ v.result),steps [.read,.read,.read,.jump,.write]⟩)
  let l := table n (cardAt z p R y)
  let s := Sparse.select z p t.result
  ⟨⟨l.result,v.result,s.result⟩,v.time+t.time+l.time+s.time+
    steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩

theorem cardAt_exact (z : Buffer V) (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K)
    (y : Fin n → K) (i : Fin n) :
    let a := cardAt z p R y i
    Indexed a.result.keys ∧ a.result.label = (emit p R y i).result ∧
      a.time = (emit p R y i).time := by
  simp only [cardAt,Card.label,emit,(install_keys z p _).1,(install_keys z p _).2.1,
    (install_keys z p _).2.2,true_and]

theorem cardTable_exact (z : Buffer V) (p : Fin n → V) (R : FastLDMI.Scan.State (Fin n) K)
    (y : Fin n → K) :
    let a := cardTable z p R y
    a.result.Ok ∧ a.result.chart = (emitAll p R y).result ∧ a.time = (emitAll p R y).time := by
  refine ⟨?_,?_,?_⟩
  · simp only [cardTable,Index.Ok,table_result]
    exact ⟨fun _ => (cardAt_exact _ _ _ _ _).1, (install_keys _ _ _).1⟩
  · simp only [cardTable,Index.chart,emitAll,table_result,(cardAt_exact z p R y _).2.1,
      (install_keys z p _).2.1]
  simp only [cardTable,emitAll,table_time,(cardAt_exact z p R y _).2.2,(install_keys z p _).2.2]

end FastLDMI.Audit.Sites
