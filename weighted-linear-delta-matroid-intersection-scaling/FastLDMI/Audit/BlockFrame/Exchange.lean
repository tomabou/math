import FastLDMI.Audit.BlockFrame.Capture
import FastLDMI.Tier.Maximum.Exchange

/-! The actual selected list and the actual cached matrix are supplied by the same two charged calls as in Maximum.exchange. -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.BlockFrame
open Polar Polar.Bundle Arbor DTree DTree.Root MM Arms.Dag
open Tier Tier.Traverse Tier.Stream Tier.Service
noncomputable section
set_option synthInstance.maxSize 1100

variable {T I G K : Type} [Field K] [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] [DecidableEq K] {k m : ℕ}

open DTree.Online Scaling

def exchangeWithBlocks (g₀ : Kernels) (a : Axis T) (v : Index (Axes T I)) (h : Axes T I)
    (u₀ : Store (Axes T I) K) (t : Finset T) (sel : Finset (Axes T I))
    (σ : Axes T I ≃ Fin m) (X : Traverse.State (Axes T I) K)
    (Z : Matrix (Axes T I) (Axes T I) K) (J : Stream.Jobs (Axes T I) K k) :=
  let φ := marks v J
  let u := DTree.Registry.build v u₀.m id φ.value k
  let e : Inquiry (Axes T I) K := DTree.answer (sparse K g₀) X Z φ.value J k le_rfl
  let B := DTree.Root.cache v u₀
  let j := Maximum.list a t
  let y := captureWithBlocks t j.value u.value v g₀ h sel B.value
    (subcalls e id u.value)
  let z := Maximum.emit σ t y.value
  (⟨z.value,φ.cost+u.cost+B.cost+j.cost+y.cost+z.cost+steps [
    .read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .jump,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (Finset (Fin m)))

theorem exchange_eq (g₀ : Kernels) (a : Axis T) (v : Index (Axes T I)) (h : Axes T I)
    (u₀ : Store (Axes T I) K) (t : Finset T) (sel : Finset (Axes T I))
    (σ : Axes T I ≃ Fin m) (X : Traverse.State (Axes T I) K)
    (Z : Matrix (Axes T I) (Axes T I) K) (J : Stream.Jobs (Axes T I) K k) :
    exchangeWithBlocks g₀ a v h u₀ t sel σ X Z J =
      Maximum.exchange g₀ a v h u₀ t sel σ X Z J := by
  simp only [exchangeWithBlocks,capture_eq,Maximum.exchange]

end
end FastLDMI.Audit.BlockFrame
