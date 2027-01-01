import FastLDMI.Audit.BlockFrame.Frames

/-! The terminal projection receives the two arrays, the working mask and the cache references used by Maximum.perform. -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.BlockFrame
open Polar Polar.Bundle Arbor DTree DTree.Root MM Arms.Dag
open Tier Tier.Traverse Tier.Stream Tier.Service
noncomputable section
set_option synthInstance.maxSize 1100

variable {T I G K : Type} [Field K] [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] [DecidableEq K] {k m : ℕ}

open DTree.Online

variable [Fintype G] [DecidableEq G] {g : Axes T I → G}

def captureWithBlocks (s : Finset T) (j : Index s) (u : DTree.Registry g)
    (v : Index (Axes T I)) (g₀ : Kernels) (h : Axes T I) (p : Finset (Axes T I))
    (B : Matrix (Axes T I) (Axes T I) K) (ask : Children g K) :=
  let x := (maximum v B s j).result
  let y := Maximum.initial u v p
  let q := Maximum.perform j u v g₀ h y.value x.value.1 x.value.2 B ask
  (⟨q.value,x.cost+y.cost+q.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (Finset (Axes T I)))

theorem capture_eq (s : Finset T) (j : Index s) (u : DTree.Registry g)
    (v : Index (Axes T I)) (g₀ : Kernels) (h : Axes T I) (p : Finset (Axes T I))
    (B : Matrix (Axes T I) (Axes T I) K) (ask : Children g K) :
    captureWithBlocks s j u v g₀ h p B ask =
      Maximum.capture j u v g₀ h (Maximum.atTerminal I s) p B ask := by
  simp only [captureWithBlocks,maximum_eq,Maximum.capture]

end
end FastLDMI.Audit.BlockFrame
