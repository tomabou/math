import FastLDMI.Audit.BlockFrame.Frames
import FastLDMI.DTree.Submit

/-! In the root inquiry the charged cache is materialized once. The actual frame and its cost are supplied to the downstream projection. -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.BlockFrame
open Polar Polar.Bundle Arbor DTree DTree.Root MM Arms.Dag
open Tier Tier.Traverse Tier.Stream Tier.Service
noncomputable section
set_option synthInstance.maxSize 1100

variable {T I G K : Type} [Field K] [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] [DecidableEq K] {k m : ℕ}

def submitWithBlocks (q : Processor K) (v : Index (Axes T I)) (u₀ : Store (Axes T I) K)
    (x : Ends T) (h : Axes T I) (X : Traverse.State (Axes T I) K)
    (A : Matrix (Axes T I) (Axes T I) K) (J : Stream.Jobs (Axes T I) K k) :
    Result (Finset (Axes T I)) :=
  let φ := marks v J
  let u := Registry.build v u₀.m id φ.value k
  let e : Inquiry (Axes T I) K := answer q X A φ.value J k le_rfl
  let B := cache v u₀
  let b := (root v B.value x).result
  let y := pressed q e v u₀ u.value h B.value b.value.1 b.value.2
  ⟨y.value.chosen,φ.cost+u.cost+B.cost+b.cost+y.cost+steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,
    .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.write]⟩

theorem submit_eq (q : Processor K) (v : Index (Axes T I)) (u₀ : Store (Axes T I) K)
    (x : Ends T) (h : Axes T I) (X : Traverse.State (Axes T I) K)
    (A : Matrix (Axes T I) (Axes T I) K) (J : Stream.Jobs (Axes T I) K k) :
    submitWithBlocks q v u₀ x h X A J = Root.submit q v u₀ x h X A J := by
  simp only [submitWithBlocks,root_eq,Root.submit]

end
end FastLDMI.Audit.BlockFrame
