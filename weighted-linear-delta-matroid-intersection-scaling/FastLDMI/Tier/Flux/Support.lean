import FastLDMI.Tier.Flux.Void
import FastLDMI.Numeric.Dynamic.Flips

/-! # The principal pivot is small when few saved bits change -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic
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

theorem picked (h : Replay.Run z r e u₀.B X J v R) (q : Proposal z e u₀.B t J)
    (n : z.contact = Route.roots (z.stage 0))
    (g : z.stage k = beginFrom u₀ Y)
    (b : Seat A c U p w P u₀.toBed M) (l : Cache P Y All u₀ M) :
    let D := physical (z.stage 0) (pull e J)
    D = axes t (hits D) := by
  have x : Rewrite.Witness P c U p w := b.input
  have y : Exposed (z.stage 0) (∅ : Finset I) := by simp [Exposed]
  obtain ⟨θ,a⟩ := q.choice
  obtain ⟨o,s⟩ := Live.done h n a (y.unmarked P) g (x.compatible _ _ _) l
  apply Rewrite.support (S:=selection (remark P ∅) (z.stage 0) (pull e J))
    (c:=c) (U:=U) (p:=p) (w:=w) (x.relabel ∅) s.together
  intro i
  have m : Alone (z.stage k) (inl i) := by
    rw [g]; exact point_old l (by rw [x.mate]; rfl)
  exact (actual m _).trans ((mem_pull ..).trans (q.terminals i))

theorem count (h : Committed z r e u₀.B X c t p w J f) (q : Proposal z e u₀.B t J)
    (n : z.contact = Route.roots (z.stage 0))
    (g : z.stage k = beginFrom u₀ Y)
    (b : Seat A c U p w P u₀.toBed M) (l : Cache P Y All u₀ M)
    (y : r.len ≤ policy.threshold^2) (d : 0 < policy.threshold) :
    J.card ≤ t.card + 2*flips c.saved f.saved.saved + 2*policy.threshold := by
  obtain ⟨v,R,θ,u,a,_,_⟩ := h.trace
  have b := congrArg Finset.card (picked u q n g b l)
  rw [axes_card] at b
  rw [flips_eq,h.saved,corrected,stamped]
  dsimp only
  rw [LDMI.xor_cancel]
  have s := choice_size (z.fixed 0) a
  rw [card_pull] at s
  rw [r.length_eq] at y
  have t := limit z.bottom y d
  omega


end
end FastLDMI.Tier.Flux
