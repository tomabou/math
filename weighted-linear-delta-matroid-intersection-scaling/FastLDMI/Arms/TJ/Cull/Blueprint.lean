import FastLDMI.Arms.TJ.Cull.Recolor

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

variable {z : Option I} {tag : I × I}

structure Blueprint (M : I → Symbol I K) (A L : Finset I) (φ : I → I) (J : Finset I)
    (ψ : I → I) (P : Script I K) (a b k : I) (z : Trail I K) (Z : Finset I) : Prop where
  design : Pattern P a b k z
  input₁ : a ∈ Z
  input₂ : b ∈ Z
  cells : z.reads ⊆ Z
  key : k ∈ Z
  outside : ∀ i ∈ live A J ψ, i ∈ Z → i = k
  sub : Z ⊆ live A L φ
  route : Route A L φ J ψ
  repaint : ∀ ρ, Paint (view M ρ) A L φ → P.Silent ρ → Paint (view M ρ) A J ψ
  new : ∀ i ∈ roots A φ, ψ i = k ∨ ψ i = i

namespace Blueprint

theorem exact (u : Blueprint M A L φ J ψ P a b k l₀ Z)
    (v : Direct M) (p : Paint (view M 0) A L φ) (q : Denominator M A k z)
    (U : Finset I) (tag : I × I) :
    Result A L φ J ψ U (P.deck [] tag) (Pattern.answer M P A J ψ U a b k l₀ z tag) := by
  refine u.design.commit u.input₁ u.input₂ u.cells u.key u.outside u.sub u.route ?_ U tag
  intro ρ l i m
  obtain ⟨η,d,e⟩ := assign p v ρ
  have y := u.design.access (tag:=tag) (u.sub u.input₁) (u.sub u.input₂) (u.cells.trans u.sub)
  have s := u.repaint η d (Script.quiet.mp ((y.transfer e).mp (Script.quiet.mpr l)))
  rw [e _ (mem_union_left _ m),e _ (u.route.lives
    (mem_union_left _ (u.route.root i (mem_roots.mp m).1)))]
  exact decode_ratio s q v (mem_roots.mp m).1 (u.new i m)

end Blueprint

end Cull

end
end FastLDMI.Arms.TJ
