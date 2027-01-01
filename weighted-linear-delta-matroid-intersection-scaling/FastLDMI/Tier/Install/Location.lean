import FastLDMI.Tier.Install.PlaceRoot

/-! # Reusability of the newly written store -/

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


namespace Committed
variable [DecidableEq K] (h : Committed z r e u₀.B X c t p w J f)
include h

theorem clear (l : Rewrite.Large (z.stage 0) policy.threshold)
    {s : ℤ} (o : policy.within s) (a : z.stage k = beginFrom u₀ Y) :
    Clear f.bank All f.tree s := by
  obtain ⟨v,R,θ,y,q,m,b⟩ := h.trace
  rw [m,b]
  exact (carry y q l o a _).2

theorem marked (l : Rewrite.Large (z.stage 0) policy.threshold)
    (o : policy.within 0) (a : z.stage k = beginFrom u₀ Y) :
    ∃ v R, Replay.Run z r e u₀.B X J v R ∧ Marked z e J v k f.tree := by
  obtain ⟨v,R,θ,y,q,m,b⟩ := h.trace
  rw [b]
  exact ⟨_,_,y,(carry y q l o a _).1⟩

theorem position (l : Rewrite.Large (z.stage 0) policy.threshold)
    (o : policy.within 0) (a : z.stage k = beginFrom u₀ Y)
    {G : Type} {g : Axes T I → G} {dist : G → G → ℤ}
    (q : Placed g dist u₀.toBed) (d : ∀ i, dist (g i) (g i) = 0)
    (v : ∀ i j k, dist (g i) (g k) ≤ dist (g i) (g j) + dist (g j) (g k)) :
    Placed g dist f.tree.toBed := by
  obtain ⟨_,_,m,n⟩ := h.marked l o a
  exact placed m n a q d v

theorem groups (l : Rewrite.Large (z.stage 0) policy.threshold)
    (o : policy.within 0) (a : z.stage k = beginFrom u₀ Y) (i j : Axes T I) :
    f.tree.m i = f.tree.m j ↔ u₀.m i = u₀.m j := by
  obtain ⟨_,_,_,n⟩ := h.marked l o a
  rw [n.iff,a]; rfl

end Committed


end
end FastLDMI.Tier.Install
