import FastLDMI.Arms.TJ.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

/-!
# Greedy independence and quotient coordinates for terminal comparisons

A mask marks the currently free symbols. The live variables are the current
ordinary roots and the private positions not yet retired. No condition is
imposed on how non-root symbols are represented. A step takes the pre-state
and post-state of a recorded probe and can therefore be applied after each
probe, including at an arbitrary boundary in the schedule.
-/

def live (A L : Finset I) (φ : I → I) := roots A φ ∪ (L \ A)

def Allowed (U : Finset I) (ρ : I → K) := ∀ i ∉ U, ρ i = 0

structure Reply (I K : Type) where
  keep : List (Label I K)
  free : Finset I
  ratio : I → K

structure Valid (A L : Finset I) (φ : I → I) (J : Finset I) (ψ : I → I)
    (U : Finset I) (l : List (Label I K)) (p : Reply I K) : Prop where
  sub : p.keep.Sublist l
  quiet : ∀ ρ, Allowed U ρ → (QuietList ρ p.keep ↔ QuietList ρ l)
  first : ∀ ρ, Allowed U ρ → ∀ v, Leading ρ v p.keep → Leading ρ v l
  use : ∀ a v b, p.keep = a ++ v :: b →
    ∃ ρ, Allowed U ρ ∧ QuietList ρ a ∧ v.2.f.val ρ ≠ 0
  mask : p.free ⊆ live A J ψ
  zero : ∀ ρ, Allowed U ρ → QuietList ρ p.keep →
    ∀ i ∈ live A J ψ, i ∉ p.free → ρ i = 0
  ratio : ∀ ρ, Allowed U ρ → QuietList ρ p.keep →
    ∀ i ∈ roots A φ, ρ i = p.ratio i * ρ (ψ i)
  lift : ∀ τ, Allowed p.free τ → ∃ ρ, Allowed U ρ ∧ QuietList ρ p.keep ∧
    ∀ i ∈ live A J ψ, ρ i = τ i

abbrev Work (I K : Type) := Board I K × Finset I × Finset I × (I → I) ×
  Finset I × (I → I) × Finset I × (I × I) × Script I K

abbrev Worker (I K : Type) := Scaling.Task (Work I K) (Reply I K)

structure Handles (p : Worker I K) (c : ℕ) : Prop where
  det : p.Deterministic
  run : ∀ {C : Board I K} {A L φ i j J ψ P}, Paint (view (symbols C) 0) A L φ →
    Probe (symbols C) A L φ i j J ψ P → ∀ U,
    ∃ y, p.Under (C,A,L,φ,J,ψ,U,(i,j),P) y (c*(Fintype.card I+1)*(P.size+1)) ∧
      Valid A L φ J ψ U (P.deck [] (i,j)) y

abbrev Request (I K : Type) := Board I K × Finset I × Finset I × (I → I) ×
  Finset I × List (I × I) × List (Script I K)

abbrev Machine (I K : Type) := Scaling.Task (Request I K) (Reply I K)

structure Serves (p : Machine I K) (c : ℕ) : Prop where
  det : p.Deterministic
  run : ∀ {C : Board I K} {A L φ T J ψ S}, Paint (view (symbols C) 0) A L φ →
    Fade (view (symbols C) 0) univ L → Series (symbols C) A L φ T J ψ S → ∀ U,
    ∃ y, p.Under (C,A,L,φ,U,T,S) y (c*(Fintype.card I+1)*(nodes S+T.length+1)) ∧
      Valid A L φ J ψ U (publish T S) y

end Cull

end
end FastLDMI.Arms.TJ
