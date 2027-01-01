import FastLDMI.Tier.Install.Commit

/-! # Metered principal pivot, odd solves, adaptive replay and write-back -/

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


variable [DecidableEq K]

def run (r : Axis (Axes T I)) (a : Axis T) (b : Axis I) (g : MM.Kernels)
    (h : 0 < m) (mode : Adapt.Mode) (H : ℕ) (c : Record I)
    (t : Finset T) (p : T → ℤ) (w : I → ℤ) (x : Traverse.State (Axes T I) K)
    (e : Axes T I ≃ Fin m) (F : Stream.Jobs (Axes T I) K k)
    (X : Stream.Square K m k) (J : Finset (Fin m)) := do
  let v ← Replay.produce r g h mode H e F x J X
  execute r a b c t p w x e F v J

def costBound (B C ε : ℝ) (N l m k H M u a d : ℕ) (mode : Adapt.Mode) :=
  Replay.price B C ε N l m k H M u a d mode + 1 + 4200*(l+1)^2

theorem run_spec (a : Axis T) (b : Axis I) (q : Proposal z e u₀.B t J)
    (h : Reform.Conditions g₀ ε S₀ T₀ B₀ C₀ m N₀ H M₀ u' s')
    (n : z.contact = Route.roots (z.stage 0)) (o : z.stage k = beginFrom u₀ Y)
    (y : Seat A c U p w P u₀.toBed M) (d : X = Stream.result r e F u₀.B)
    (m₀ : Reform.Geometry e F H) (mode : Adapt.Mode) :
    (run r a b g₀ h.pos mode H c t p w (z.stage 0) e F X J).Ensures
      (Committed z r e u₀.B (Trial.overlay X (z.stored e)) c t p w J)
      (costBound B₀ C₀ ε N₀ r.len m k H M₀ u' s'
        (J.card + (Stream.mandatory F k).card) mode) := by
  unfold run costBound
  apply (Replay.produce_spec h (q.candidate y o d) n m₀ mode).then_do
  rintro v ⟨R,u⟩
  exact execute_spec a b u (m₀.size.trans_eq (Stream.axis_length r e).symm) q c p w


end
end FastLDMI.Tier.Install
