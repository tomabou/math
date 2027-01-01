import FastLDMI.TS2.Physical.State
import FastLDMI.TS2.Write.Complete

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Atlas

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {p : Place a n m} {z y z₀ : State a K}

/-- A logical view of the same arrays. Outside the active axis all columns
are zero. The fields unused by this calculation are zero throughout. -/
def snap (d : Fin a → V) (γ : V → Fin a) (z : State a K) : Info V K where
  price := 0
  height i := z.height (γ i)
  output i := univ.filter fun j => d (γ j) = j ∧ z.pick (γ i) (γ j) = true
  physical := 0
  transform := 0
  grade := Matrix.of fun i j => if d (γ j) = j then z.grade (γ i) (γ j) else 0

structure Grid (D : V → Prop) (d : Fin a → V) (γ : V → Fin a) : Prop where
  span : Span D d
  left : Function.LeftInverse γ d

namespace Grid
variable (v : Grid D d γ)
include v

theorem right (a : D i) : d (γ i) = i := by
  obtain ⟨j,rfl⟩ := v.span.fill i a
  rw [v.left]

theorem out (h : ¬D j) (z : State a K) (i : V) :
    j ∉ (snap d γ z).output i ∧ (snap d γ z).grade i j = 0 := by
  have b : d (γ j) ≠ j := fun y => h (y ▸ v.span.mem (γ j))
  simp [snap,b]

theorem model (z : State a K) : Models d (snap d γ z) z := by
  constructor
  · ext i j
    simp [snap,v.left i,v.left j]
  · intro i
    simp [snap,v.left i]
  intro i j
  simp [snap,v.left i,v.left j]

theorem contained (u : ∀ i j, C (d i) → ¬C (d j) →
    z.pick i j = false ∧ z.grade i j = 0) (w : ∀ i, C i → D i) :
    Contained C (snap d γ z) := by
  intro i a j b
  obtain ⟨i,rfl⟩ := v.span.fill i (w i a)
  by_cases t : D j
  · obtain ⟨j,rfl⟩ := v.span.fill j t
    obtain ⟨m,t⟩ := u i j a b
    simp [snap,v.left i,v.left j,m,t]
  exact ⟨(v.out t z _).1,rfl,rfl,(v.out t z _).2⟩

end Grid

end Atlas

end
end FastLDMI.TS2
