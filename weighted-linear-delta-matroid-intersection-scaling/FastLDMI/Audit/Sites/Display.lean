import FastLDMI.Audit.Sites.Global
import FastLDMI.Gale.Inspect

/-!
Keep both lists returned by the global survey. All labels are emitted
directly in the compact root table, and the residual list becomes the
input of the next local survey.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

noncomputable section

structure BoardOut (V K : Type) where
  count : ℕ
  labels : Fin count → Label V K
  rest : List V

def BoardOut.sheet (q : BoardOut V K) : Gale.Sheet V K :=
  ⟨q.count,fun i => (q.labels i).site,q.rest.toFinset⟩

def BoardOut.Valid (d : Axis V) (q : BoardOut V K) :=
  (∀ i, Ready d (q.labels i).rows) ∧ Ready d q.rest

def globalSite (d : Axis V) (T : FastLDMI.Scan.State V K) (x : V → K) (i : V) :
    Measured (Label V K) :=
  let a := Gale.write (fun j => ⟨decide (T.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
    d.indices
  let w := Gale.normal d T x i
  ⟨⟨a.result,i,w.result⟩,a.time+w.time+
    steps [.read,.jump,.read,.read,.read,.jump,.read,.write,.write,.write]⟩

def globalTable (d : Axis V) (s : Finset V) (T : FastLDMI.Scan.State V K)
    (x : V → K) (l : List V) : Measured (BoardOut V K) :=
  let u := compact l
  let a := table l.length fun j => globalSite d T x (u.result j)
  let b := Gale.residue d T s
  ⟨⟨l.length,a.result,b.result⟩,u.time+a.time+3*l.length+b.time+
    steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,
      .write,.write]⟩

theorem global_exact (d : Axis V) (s : Finset V) (T : FastLDMI.Scan.State V K)
    (x : V → K) (l : List V) :
    let q := globalTable d s T x l
    q.result.Valid d ∧ Gale.showAll d s T x l = ⟨q.result.sheet,q.time⟩ := by
  refine ⟨⟨fun i => ?_,?_⟩,?_⟩
  · simp only [globalTable,table_result]
    exact emitted d _
  · exact emitted d _
  simp only [globalTable,Gale.showAll,BoardOut.sheet,table_result,table_time]
  rfl

variable [Fintype V] [DecidableEq K]

def displayRows (d : Axis V) (l r : List V) (s : Finset V) (D : FastLDMI.Scan.Data V K) :
    Measured (BoardOut V K) :=
  let t := Gale.patch d r s D
  let v := Spoke.split d t.result l r
  let a := Gale.indices d v.val.1
  let b := globalTable d s v.val.1 v.val.2 a.result
  let m := a.time+b.time+steps [.read,.jump,.read,.jump,.read,.write]
  let w := v.time+m+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.write]
  ⟨b.result,t.time+w+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

theorem display_exact (d : Axis V) (l r : List V) (s : Finset V) (D : FastLDMI.Scan.Data V K) :
    let q := displayRows d l r s D
    q.result.Valid d ∧ Gale.display d l r s D = ⟨q.result.sheet,q.time⟩ := by
  dsimp only [displayRows]
  constructor
  · exact (global_exact _ _ _ _ _).1
  simp only [Gale.display,Gale.extract,Gale.sheet,(global_exact _ _ _ _ _).2]

end

end FastLDMI.Audit.Sites
