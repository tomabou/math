import FastLDMI.Tier.Clip.Trace
import FastLDMI.Tier.Clip.Result

/-! # Simultaneous propagation of clipping and shallow visibility -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Flux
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


structure Carried (policy : Policy) (Y : Bin (Axes T I) K) (u : Store (Axes T I) K)
    (f : Snapshot T I K) : Prop where
  normal : Normal policy.threshold f.bank All f.tree
  shallow : ∀ {old}, ExtendsPolicy old policy → ∀ i,
    Readable old (beginFrom u Y) i → Readable old (beginFrom f.tree f.bank) i

theorem Committed.carried (g : Committed z r e u₀.B X c t p w J f)
    (a : Normal policy.threshold Y All u₀) (d : z.stage k = beginFrom u₀ Y) :
    Carried policy Y u₀ f := by
  refine ⟨g.preserve a d,?_⟩
  obtain ⟨_,_,_,h,q,m,o⟩ := g.trace
  rw [m,o]
  intro old w i j
  exact Flux.trace_finish h q _ d w j

end
end FastLDMI.Tier.Install
