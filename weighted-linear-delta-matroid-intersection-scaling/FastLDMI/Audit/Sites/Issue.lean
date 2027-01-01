import FastLDMI.Audit.Sites.Address
import FastLDMI.Audit.Sites.Stamped
import FastLDMI.Audit.Sites.Display

/-!
Emit indexed descriptors directly from the global scan. The sentinel
in `writeIndex` allows subsequent use of a three-step bit read on these
addresses. All label rows survive compaction and table creation.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
noncomputable section
structure Roll (V K : Type) where
  count : ℕ
  cards : Fin count → Card V K
  rest : List V

def Roll.board (q : Roll V K) : BoardOut V K :=
  ⟨q.count,fun i => (q.cards i).label,q.rest⟩

def Roll.Good (q : Roll V K) := ∀ i, Direct (q.cards i).keys

def issue (z : Buffer V) (d : Axis V) (T : FastLDMI.Scan.State V K)
    (x : V → K) (i : V) : Measured (Card V K) :=
  let t := writeIndex z d.len (fun j => ⟨decide (T.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
    d.indices
  let w := Gale.normal d T x i
  ⟨⟨t.result,i,w.result⟩,t.time+w.time+
    steps [.read,.jump,.read,.read,.read,.jump,.read,.write,.write,.write]⟩

theorem issue_exact (z : Buffer V) (d : Axis V) (T : FastLDMI.Scan.State V K)
    (x : V → K) (i : V) :
    let q := issue z d T x i
    Direct q.result.keys ∧ q.result.label = (globalSite d T x i).result ∧
      q.time = (globalSite d T x i).time := by
  simp only [issue,globalSite,Card.label,(writeIndex_exact z d _).1,(writeIndex_exact z d _).2.1,
    (writeIndex_exact z d _).2.2,true_and]

def issueTable (z : Buffer V) (d : Axis V) (s : Finset V) (T : FastLDMI.Scan.State V K)
    (x : V → K) (l : List V) : Measured (Roll V K) :=
  let u := compact l
  let a := table l.length fun j => issue z d T x (u.result j)
  let b := Gale.residue d T s
  ⟨⟨l.length,a.result,b.result⟩,u.time+a.time+3*l.length+b.time+
    steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,
      .write,.write]⟩

theorem issueTable_exact (z : Buffer V) (d : Axis V) (s : Finset V)
    (T : FastLDMI.Scan.State V K) (x : V → K) (l : List V) :
    let t := issueTable z d s T x l
    t.result.Good ∧ t.result.board = (globalTable d s T x l).result ∧
      t.time = (globalTable d s T x l).time := by
  refine ⟨?_,?_,?_⟩
  · simp only [issueTable,Roll.Good,table_result]
    exact fun _ => (issue_exact _ _ _ _ _).1
  · simp only [issueTable,Roll.board,globalTable,table_result,(issue_exact z d T x _).2.1]
  simp only [issueTable,globalTable,table_time,(issue_exact z d T x _).2.2]

variable [Fintype V] [DecidableEq K]

def issueDisplay (z : Buffer V) (d : Axis V) (l r : List V) (s : Finset V)
    (D : FastLDMI.Scan.Data V K) : Measured (Roll V K) :=
  let t := Gale.patch d r s D
  let v := Spoke.split d t.result l r
  let a := Gale.indices d v.val.1
  let b := issueTable z d s v.val.1 v.val.2 a.result
  let m := a.time+b.time+steps [.read,.jump,.read,.jump,.read,.write]
  let w := v.time+m+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.write]
  ⟨b.result,t.time+w+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

theorem issueDisplay_exact (z : Buffer V) (d : Axis V) (l r : List V) (s : Finset V)
    (D : FastLDMI.Scan.Data V K) :
    let t := issueDisplay z d l r s D
    t.result.Good ∧ t.result.board = (displayRows d l r s D).result ∧
      t.time = (displayRows d l r s D).time := by
  simp only [issueDisplay,displayRows,(issueTable_exact z d s _ _ _).1,
    (issueTable_exact z d s _ _ _).2.1,(issueTable_exact z d s _ _ _).2.2,true_and]

end
end FastLDMI.Audit.Sites
