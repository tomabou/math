import FastLDMI.Arms.TJ.Cull.Release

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

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {x y u : K} {g : Bool} {tag : I × I}

namespace Pattern

def answer (M : I → Symbol I K) (P : Script I K) (A J : Finset I) (ψ : I → I)
    (U : Finset I) (a b k : I) (z : Trail I K) (d : Option I) (tag : I × I) : Reply I K :=
  let r := chosen U a b z
  ⟨select (P.deck [] tag) r.bits,remain (live A J ψ) U k r.free,byRoot M ψ k d⟩

theorem commit {c : Option I} (p : Pattern P a b k l₀) (u : a ∈ Z) (v : b ∈ Z)
    (r : l₀.reads ⊆ Z) (d : k ∈ Z) (e : ∀ i ∈ live A J ψ, i ∈ Z → i = k)
    (sub : Z ⊆ live A L φ) (tr : Route A L φ J ψ)
    (bnd : ∀ ρ, P.Silent ρ → ∀ i ∈ roots A φ, ρ i = byRoot M ψ k c i * ρ (ψ i))
    (U : Finset I) (tag : I × I) : Result A L φ J ψ U (P.deck [] tag)
      (answer M P A J ψ U a b k l₀ c tag) := by
  have j := (p.match_bits U tag).selects
  refine ⟨⟨j.sub,j.quiet,j.first,j.use,filter_subset _ _,?_,?_,?_⟩,tr,
    p.access (sub u) (sub v) (r.trans sub)⟩
  · intro ρ h z i l f
    exact survivor l h (p.blocked h (Script.quiet.mp ((j.quiet ρ h).mp z))) f
  · intro ρ h z
    exact bnd _ (Script.quiet.mp ((j.quiet ρ h).mp z))
  intro τ h
  obtain ⟨ρ,m,y,w⟩ := p.patch u v r d e h
  exact ⟨ρ,m,(j.quiet _ m).mpr (Script.quiet.mpr y),w⟩

end Pattern

end Cull

end
end FastLDMI.Arms.TJ
