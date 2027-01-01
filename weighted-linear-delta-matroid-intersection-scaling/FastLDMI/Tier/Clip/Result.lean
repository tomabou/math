import FastLDMI.Tier.Clip.Replay
import FastLDMI.Tier.Install.Commit

/-! # The normalization invariant for complete and partial request boundaries -/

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


theorem Committed.normal {m₀ : ℕ} (g : Committed z r e u₀.B X c t p w J f)
    (a : Proper m₀ (z.stage 0)) : Normal m₀ f.bank All f.tree := by
  obtain ⟨v,R,θ,h,d,m,o⟩ := g.trace
  rw [m,o]
  exact a.rebuild _ h d

theorem Committed.full (m₀ : ℕ) (g : Committed z r e u₀.B X c t p w J f)
    (d : policy.limit = none) : Normal m₀ f.bank All f.tree := by
  obtain ⟨_,_,v⟩ := z.valid 0
  exact g.normal (Proper.cleared _ v z.bottom d)

theorem Committed.preserve {m₀ : ℕ} (g : Committed z r e u₀.B X c t p w J f)
    (a : Normal m₀ Y All u₀) (d : z.stage k = beginFrom u₀ Y) :
    Normal m₀ f.bank All f.tree := by
  have y : Proper m₀ (z.stage k) := by rw [d]; exact a.initial
  exact g.normal (y.back (z:=z) (Nat.zero_le _))

end
end FastLDMI.Tier.Install
