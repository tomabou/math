import FastLDMI.Tier.Maximum.Selected

/-! # The arbitrary support satisfies the replay certification -/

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

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 350000 in
theorem answer (s : Seat A c U p w P u₀.toBed L)
    (a : z.stage k = beginFrom u₀ Y)
    (v : Assigned z k id reg)
    {j : Replies (name u₀.m) K}
    (r : ∀ i, requires z σ le_rfl id reg.head False i (j i))
    (b : let B := tight u₀.q u₀.B
         let l := atTerminal I t
         IsUnit (table reg.head (signals j) (-(B.submatrix l l)) (-(B.submatrix l id)) B).det) :
    Answered z σ u₀ t (choices j) := by
  have l (t : Finset T) : Solo (z.stage k) (terms I t) := by rw [a]; exact DTree.Root.terminals s Y _
  have h (i j : Axes T I) (e : (z.stage k).m i = (z.stage k).m j) :
      name u₀.m i = name u₀.m j := by
    rw [a] at e
    exact Subtype.ext e
  obtain ⟨Q,R,m,f,w,d,n,_⟩ := merged (l t) v h r
  have u : Alt u₀.B := s.sheet.alt (Span.all _)
  have b₀ : Respects (-(z.stage k).q) (z.stage k).q u₀.B := by
    rw [a]; exact s.sheet.allowed (Span.all _)
  have z₀ := closed (tight_alt u u₀.q) (at_injective I t) f.2.plane
    (Q:=direct _ Q) (by rw [all_terms]; exact w) (m.clear.mp b)
  obtain ⟨y,e⟩ := DTree.Root.realize u b₀ f (by rw [a]; exact z₀)
  rw [Answered,pull_output]
  refine ⟨⟨?_,y,e,?_⟩,n⟩
  · rw [pull_output]; exact (l _).choice d
  intro i
  have h := (l univ).exclude d (inl i) ((in_terms _).mpr (mem_univ i))
  simp [output,σ.injective.eq_iff,h]

end
end FastLDMI.Tier.Maximum
