import FastLDMI.DTree.Ticket

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {x : Ends T} {X : Traverse.State (Axes T I) K}
    {q : Processor K} {d N : ℕ} {R : ℝ} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {u : Registry (name u₀.m)}

/-! # Returning two explicit output masks -/

def selected : Ends T → T → Bool
  | none,_ => false
  | some (i,j),k => decide (k = i ∨ k = j)

def inSet (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) (i : Fin m) : Bool :=
  let j := σ.symm i
  if j ∈ D then true else match j with
  | inl t => selected x t
  | inr _ => false

omit [Fintype T] in
theorem selected_iff (x : Ends T) (i : T) : selected x i = true ↔ i ∈ chosen x := by
  rcases x with _|⟨j,k⟩ <;> simp [selected,chosen]

omit [Fintype T] [Fintype I] in
theorem inSet_iff (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) (i : Fin m) :
    inSet σ x D i = true ↔ i ∈ result σ x D := by
  obtain ⟨j,rfl⟩ := σ.surjective i
  rcases j with j|j <;>
    simp [inSet,result,σ.injective.eq_iff,terms,selected_iff]

def selectionSteps := steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,
  .read,.write]

def inSetSteps := steps [.read,.read,.read,.read,.write,.read,.read,.jump,.read,.jump,
  .read,.read,.read,.jump,.write] + selectionSteps

def emit (a : Axis T) (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) :
    Result (Finset T × Finset (Fin m)) :=
  let b := (Index.ofAxis a).fill false fun i => ⟨selected x i,selectionSteps⟩
  let n := Index.numbers m
  let c := n.value.fill false fun i => ⟨inSet σ x D i,inSetSteps⟩
  ⟨(Blocking.Emit.bits b.value,Blocking.Emit.bits c.value),b.cost+n.cost+c.cost+steps [
    .read,.read,.read,.read,.read,.jump,.read,.jump,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.write,.write,.write]⟩

theorem emit_ok (a : Axis T) (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) :
    (emit a σ x D).value = (chosen x,result σ x D) ∧ (emit a σ x D).cost ≤ 140*(m+1)^2 := by
  obtain ⟨v,w⟩ := (Index.ofAxis a).fill_spec false (fun i => ⟨selected x i,selectionSteps⟩)
    (selected x) (fun _ => rfl) (n:=12) (fun _ => le_rfl)
  obtain ⟨s,t⟩ := (Index.numbers m).value.fill_spec false (fun i => ⟨inSet σ x D i,inSetSteps⟩)
    (inSet σ x D) (fun _ => rfl) (n:=27) (fun _ => le_rfl)
  have a₀ : Fintype.card T ≤ m := by
    rw [← Fintype.card_fin m,← Fintype.card_congr σ]
    exact Fintype.card_le_of_injective _ inl_injective
  rw [Index.length,Fintype.card_fin] at t
  rw [Index.length] at w
  dsimp only [emit]
  rw [v,s]
  refine ⟨Prod.ext (by ext; simp [selected_iff]) (by ext; simp [inSet_iff]),?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add w (Index.numbers_cost m)) t) 20).trans
    (by nlinarith)

end Root

end
end FastLDMI.DTree
