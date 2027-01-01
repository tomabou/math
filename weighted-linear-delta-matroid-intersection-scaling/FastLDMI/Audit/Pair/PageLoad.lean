import FastLDMI.Blocking.Pipe.Tier.LitePageLoad

/-! # Running each page with its own clock fits the width reservation -/

namespace FastLDMI
open LDMI Matrix
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset Micro Arms.Dag
open MM (Result)
open Control
noncomputable section
namespace Pairing

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
set_option maxHeartbeats 290000

variable {I X K D : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X]

variable (o : Arms.Dag.Order I) (s : Domain I) (x : I → K)

def loadActual :=
  MM.tabulate (MM.Bound.given s.levels) fun j =>
    Page.load (Lite.entries o (s.tile j.val)) x

theorem load_actual :
    (loadActual o s x).value = (Row.loadPages o s x).value ∧
    (loadActual o s x).cost ≤ (Row.loadPages o s x).cost := by
  let row := fun j : Fin s.levels => Page.load (Lite.entries o (s.tile j.val)) x
  let v := fun j => (row j).value
  let t := fun j => (row j).cost
  have a : loadActual o s x = ⟨v,2+MM.visits t (List.finRange s.levels)⟩ :=
    MM.tabulate_eq _ v t
  have g : Row.loadPages o s x = ⟨v,MM.loopCost s.levels (32*(s.width+1))⟩ :=
    MM.tabulate_uniform _ v _
  have h : ∀ j, t j ≤ 32*(s.width+1) := fun j => Row.load_budget o s j.val x
  have k := MM.visits_le t (List.finRange s.levels) h
  rw [List.length_finRange] at k
  rw [a,g]
  refine ⟨rfl,?_⟩
  simp only [MM.loopCost]
  omega

end Pairing
end
end FastLDMI
