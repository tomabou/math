import FastLDMI.Tier.Clip.Mirrors
import FastLDMI.Tier.Dues.Produce

/-! # Installing the compact archive using its own metered execution -/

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


theorem compact (A₀ : Axis T) (B₀ : Axis I) (y : Dues.agrees z r e u₀.B X J v)
    (h : k ≤ r.len) (q : Proposal z e u₀.B t J) (c : Record I) (p : T → ℤ) (w : I → ℤ) :
    (execute r A₀ B₀ c t p w (z.stage 0) e F v J).Ensures
      (Committed z r e u₀.B X c t p w J) (4200*(r.len+1)^2) := by
  obtain ⟨v₀,R,a,d⟩ := y
  have n := (execute_spec A₀ B₀ a h q c p w).1
  refine ⟨?_,execute_time _ _ _ _ _ _ _ _ _ _ _ _ h⟩
  rw [execute_val] at n ⊢
  rwa [d.incoming_eq,d.rebuild_eq]

end
end FastLDMI.Tier.Install
