import FastLDMI.Audit.Guards.Core
import FastLDMI.Arms.Finish.Search

/-! # The procedure calls used in the branches of FastLDMI.Arms.Finish.search -/

open LDMI Finset
open scoped symmDiff
namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

def searchPath (g : Kernels) (d : Axis V) (b r G : ℕ) (x : V) (l : List V)
    (P : Pack V K) : Block (Finset V) :=
  .use (.matrix (probe P x l)) fun c =>
    match c with
    | none =>
      .use (.matrix (search g d b r (G+1) l P)) fun q =>
      .finish q [.read,.jump,.read,.jump,.read,.jump,.read,.read,
          .read,.read,.jump,.read,.jump,.read,.add,.read,.read,.read,.read,.read,.read,.jump,.write]
    | some y =>
      .use (.matrix (remove y l)) fun p =>
      .use (.matrix (P.advance d g b x y)) fun u =>
      .use (.matrix (search g d b r G p u)) fun q =>
      .finish (insert x (insert y q)) [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,
          .jump,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,
          .add,.read,.add,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.write,
          .read,.read,.write,.write]

theorem search_charged (g : Kernels) (d : Axis V) (b r G : ℕ) (x : V) (l : List V)
    (P : Pack V K) :
    (searchPath g d b r G x l P).run = search g d b (r+1) (G+1) (x::l) P := by
  rw [search,searchPath]
  simp only [Block.run,Action.reply,Action.time]
  cases (probe P x l).value <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end
end FastLDMI.Arms.Finish
