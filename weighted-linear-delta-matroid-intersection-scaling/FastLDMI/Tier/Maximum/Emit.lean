import FastLDMI.Tier.Maximum.Project

/-! # Output mask and index list of the selected terminals -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Traverse Service Stream Scaling

variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {L : Polar.Change (Axes T I) K}
    {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}
    {q : DTree.Processor K} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {reg : DTree.Registry (name u₀.m)}
    {sel : Finset (Axes T I)}

set_option synthInstance.maxSize 1000

def inside (σ : Axes T I ≃ Fin m) (t : Finset T) (d : Finset (Axes T I)) (i : Fin m) : Bool :=
  let j := σ.symm i
  if j ∈ d then true else match j with
  | inl k => decide (k ∈ t)
  | inr _ => false

theorem inside_iff (σ : Axes T I ≃ Fin m) (t : Finset T) (d : Finset (Axes T I)) (i : Fin m) :
    inside σ t d i = true ↔ i ∈ output σ t d := by
  obtain ⟨j,rfl⟩ := σ.surjective i
  rcases j with j|j <;> simp [inside,output,σ.injective.eq_iff,terms]

def emit (σ : Axes T I ≃ Fin m) (t : Finset T) (d : Finset (Axes T I)) :
    Result (Finset (Fin m)) :=
  let n := Index.numbers m
  let c := n.value.fill false fun i => ⟨inside σ t d i,inSetSteps⟩
  ⟨Blocking.Emit.bits c.value,n.cost+c.cost+steps [
    .read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.write]⟩

theorem emit_ok (σ : Axes T I ≃ Fin m) (t : Finset T) (d : Finset (Axes T I)) :
    (emit σ t d).value = output σ t d ∧ (emit σ t d).cost ≤ 110*(m+1)^2 := by
  obtain ⟨s,v⟩ := (Index.numbers m).value.fill_spec false (fun i => ⟨inside σ t d i,inSetSteps⟩)
    (inside σ t d) (fun _ => rfl) (n:=27) (fun _ => le_rfl)
  rw [Index.length,Fintype.card_fin] at v
  dsimp only [emit]
  rw [s]
  exact ⟨by ext; simp [inside_iff],
    (Nat.add_le_add_right (Nat.add_le_add (Index.numbers_cost m) v) 11).trans
      (by nlinarith)⟩

def list (a : Axis T) (t : Finset T) : Result (Index t) :=
  Index.filter (Index.ofAxis a) (fun i => i ∈ t)
    (fun i => ⟨decide (i ∈ t),steps [.read,.read,.read,.write]⟩) (fun _ => decide_eq_true_iff)

theorem list_cost (a : Axis T) (t : Finset T) :
    (list a t).cost ≤ 7+14*Fintype.card T := by
  unfold list
  apply le_trans (Index.filter_cost _ _ _ _ (n:=4) (fun _ => le_rfl))
  rw [Index.length]

end
end FastLDMI.Tier.Maximum
