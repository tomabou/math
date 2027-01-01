import FastLDMI.Tier.Install.Execute
import FastLDMI.Tier.Route.Choose

/-! # The projection contract at a materialized cut -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


structure Proposal (z : Route.Locus policy F) (e : Axes T I ≃ Fin m)
    (B : Matrix (Axes T I) (Axes T I) K) (t : Finset T) (J : Finset (Fin m)) : Prop where
  choice : ∃ θ, Choice (z.stage 0) (pull e J) θ
  regular : Shows (Route.rootmap z e B * graph J 0) ∅
  budget : cost (z.prices e 0) J ≤ Route.debits F k
  terminals : ∀ i : T, e (inl i) ∈ J ↔ i ∈ t

theorem Proposal.candidate (a : Proposal z e u₀.B t J)
    (b : Seat A c U p w P u₀.toBed M) (f : z.stage k = beginFrom u₀ Y)
    (g : X = Stream.result r e F u₀.B) :
    Route.Candidate z r e u₀.B (Trial.overlay X (z.stored e)) J := by
  obtain ⟨θ,y⟩ := a.choice
  have m := Rewrite.balanced z e y
  have l : Alt u₀.B := b.sheet.alt (Span.all _)
  have n : Respects (-(z.stage k).q) (z.stage k).q u₀.B := by
    rw [f]
    exact b.sheet.allowed (Span.all _)
  have z' := z.optimum e m l n a.regular
  exact ⟨congrArg (fun u => Trial.overlay u (z.stored e)) g,l,n,m,
    (z.optimal_iff ..).mpr (le_antisymm a.budget z'),a.regular⟩


end
end FastLDMI.Tier.Install
