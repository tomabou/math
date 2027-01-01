import FastLDMI.DTree.Global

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

variable {x : Ends T} {D : Finset (Axes T I)} {want : Bool}
    {u : Registry (name u₀.m)} {j : Replies (name u₀.m) K}
    {h : Axes T I} {r : Answer (Axes T I) K}

/-! # A successful nonempty root call implies the full projection contract -/

def result (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) :=
  (D ∪ terms I (chosen x)).image σ

theorem pull_result (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) :
    Sectional.pull σ (result σ x D) = D ∪ terms I (chosen x) := by
  ext; simp [result,σ.injective.eq_iff]

omit [Fintype I] [Fintype T] in
theorem size_result (σ : Axes T I ≃ Fin m) (x : Ends T) (D : Finset (Axes T I)) :
    D.card ≤ (result σ x D).card := by
  rw [result,card_image_of_injective _ σ.injective]
  exact card_le_card subset_union_left

def Ticket (z : Route.Locus policy J) (σ : Axes T I ≃ Fin m) (u₀ : Store (Axes T I) K)
    (Y : Bin (Axes T I) K) (x : Ends T) (D : Finset (Axes T I)) :=
  Install.Proposal z σ u₀.B (chosen x) (result σ x D) ∧
    (x = none → Flux.Stable Y σ (result σ x D)) ∧
    Informs z σ k (Sectional.pull σ (result σ x D))

theorem ticket (s : Seat A c U p w P u₀.toBed M) (ok : admissible s x)
    (a : z.stage k = beginFrom u₀ Y) (v : Assigned z k id u)
    (b : let B := tight u₀.q u₀.B
         Online.Witness u.head (edge x B) (rows x B) B h
           (requires z σ le_rfl id u.head (x = none)) j r) :
    Ticket z σ u₀ Y x r.chosen := by
  have l (t : Finset T) : Solo (z.stage k) (terms I t) := by rw [a]; exact terminals s Y _
  have c (i j : Axes T I) (e : (z.stage k).m i = (z.stage k).m j) : name u₀.m i = name u₀.m j := by
    rw [a] at e
    exact Subtype.ext e
  obtain ⟨Q,R,m,f,w,t,n,g⟩ := merged (l (chosen x)) v c b.given
  have u : Alt u₀.B := s.sheet.alt (Span.all _)
  have d : Respects (-(z.stage k).q) (z.stage k).q u₀.B := by
    rw [a]; exact s.sheet.allowed (Span.all _)
  have z₀ := finish s ok (tight_alt u u₀.q) f.2.plane w (m.clear.mp b.unit)
  obtain ⟨y,e⟩ := realize u d f (by rw [a]; exact z₀)
  rw [b.chosen,Ticket,pull_result]
  refine ⟨⟨?_,y,e,?_⟩,?_,n⟩
  · rw [pull_result]; exact (l _).choice t
  · intro i
    have h := (l univ).exclude t (inl i) ((in_terms _).mpr (mem_univ i))
    simp [result,σ.injective.eq_iff,h]
  intro o i k₀
  have h := g o (inr (inl i)) (by rw [a]; exact k₀)
  simpa [result,terms,σ.injective.eq_iff] using h

theorem ticket_empty (σ : Axes T I ≃ Fin m) (z : Route.Locus policy J)
    (u₀ : Store (Axes T I) K) (Y : Bin (Axes T I) K) (x : Ends T)
    (p : ∀ _i : Axes T I, False) :
    Ticket z σ u₀ Y x ∅ := by
  have q : k = 0 := by
    by_contra n
    exact p (J ⟨0,Nat.pos_of_ne_zero n⟩).origin
  have e : terms I (chosen x) = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => (p i).elim
  rw [Ticket,pull_result]
  refine ⟨⟨?_,?_,?_,fun i => (p (inl i)).elim⟩,fun _ i => (p (inr (inl i))).elim,?_⟩
  · rw [pull_result]
    exact ⟨id,fun h => (p h).elim,fun h => (p h).elim,fun h => (p h).elim,fun h => (p h).elim⟩
  · exact shows_iff.mpr fun _ _ => funext fun i => (p (σ.symm i)).elim
  · have a : Route.debits J k = 0 := by rw [congrArg (Route.debits J) q]; rfl
    simp [result,e,a,cost]
  intro β _; exact (p (J β).origin).elim

end Root

end
end FastLDMI.DTree
