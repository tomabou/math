import FastLDMI.Audit.Sites.Coat
import FastLDMI.Arms.TJ.Tree.Base

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat
noncomputable section
variable [DecidableEq K] {A : Site V K} {xs : List V}

def finishRows (xs : List V) (D : Finset V) (m : V → V) (A : Site V K) (E : TF.Engine V K)
    (u : ℕ → Bool) : Measured (Extended.Reply V K) :=
  let y := wrapRows xs (erased D m A.zone) (Coat.skip u) E
  let z := pinsRows xs D m A y
  let w := Coat.choose D A xs
  ⟨⟨⟨wrapRows xs z.result.mask (restore z.result) y,w.result,z.result.label⟩,u⟩,
    z.time+w.time+steps [
    .read,.read,.read,.write,.write,.write,.read,.write,.write,.write,
    .read,.jump,.read,.read,.write,.write,.read,.jump,.write,.write,
    .read,.write,.write,.write,.read,.write,.write,.write,.read,.read,
    .write,.write]⟩


theorem finish_exact (v : xs = order d A.zone) (D : Finset V) (u : V → V)
    (E : TF.Engine V K) (f : ℕ → Bool) :
    finishRows xs D u A E f = Coat.finish d D u A E f := by
  dsimp only [finishRows,Coat.finish,Coat.shaded,Coat.pinned]
  rw [pins_exact v,wrap_exact v,wrap_exact v,v]

def other (xs : List V) (p : V) :=
  let x := (xs[0]?).getD p
  if x = p then (xs[1]?).getD p else x

def baseRows (xs : List V) (A : Site V K) (D : Finset V) (m : V → V) :
    Measured (Extended.Reply V K) :=
  let i := other xs A.pivot
  let z := finishRows xs D m A (TF.leaf A i) (Tree.singleton D m A i)
  ⟨z.result,steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.write,.write,
      .read,.read,.jump,.read,.read,.jump,.write,.write,.write,.read,
      .read,.write,.write] + z.time⟩


theorem base_exact (v : xs = order d A.zone) (D : Finset V) (u : V → V) :
    baseRows xs A D u = Tree.base d A D u := by
  have i : other xs A.pivot = Tree.second d A := by subst xs; rfl
  dsimp only [baseRows,Tree.base]
  rw [finish_exact v,i]

end

end FastLDMI.Audit.Sites
