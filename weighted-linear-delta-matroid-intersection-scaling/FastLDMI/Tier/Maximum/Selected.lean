import FastLDMI.Tier.Maximum.Capture

/-! # Restricting the fixed table to the selected terminal rows -/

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

def atTerminal (I : Type) (t : Finset T) : t → Axes T I := inl ∘ Subtype.val

theorem at_injective (I : Type) (t : Finset T) :
    Function.Injective (atTerminal I t) :=
  Sum.inl_injective.comp Subtype.val_injective

theorem all_terms (I : Type) [DecidableEq I] (t : Finset T) :
    univ.image (atTerminal I t) = terms I t := by
  ext i
  simp [atTerminal,terms]

theorem selected (s : Seat A c U p w P u₀.toBed L) (head : Port.hub reg.head = u₀.m)
    (a : Reg s.layout.table (axes t sel)) :
    Reg (Port.copy (atTerminal I t) (Port.hub reg.head) (tight u₀.q u₀.B)) (axes univ sel) := by
  have v := (Match.tag_test (Subtype.val_injective (p:=fun i => i ∈ t))
    Function.injective_id s.layout.table univ sel).mp
      (by simpa using a)
  rw [head]
  have e : Match.restricted s.layout.table (Subtype.val : t → T) id =
      Port.copy (atTerminal I t) u₀.m (tight u₀.q u₀.B) := by
    funext i j
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> rfl
  rwa [e] at v

def output (σ : Axes T I ≃ Fin m) (t : Finset T) (d : Finset (Axes T I)) :=
  (d ∪ terms I t).image σ

theorem pull_output (σ : Axes T I ≃ Fin m) (t : Finset T) (d : Finset (Axes T I)) :
    Sectional.pull σ (output σ t d) = d ∪ terms I t := by
  ext; simp [output,σ.injective.eq_iff]

def Answered (z : Route.Locus policy J) (σ : Axes T I ≃ Fin m)
    (u₀ : Store (Axes T I) K) (t : Finset T) (d : Finset (Axes T I)) :=
  Install.Proposal z σ u₀.B t (output σ t d) ∧
    Informs z σ k (Sectional.pull σ (output σ t d))

end
end FastLDMI.Tier.Maximum
