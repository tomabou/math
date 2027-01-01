import FastLDMI.Window.Cruise.Sailing

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

/-- The data needed to continue with the previous modes. -/
structure InForce (x : Store V K) (a : V → Star.Kind) (t : Finset V)
    (c : ℤ) (z₁ : Trace (H V)) : Prop where
  flow : Flow x.m a t x.q c
  base : Base x.m x.B t
  live : ∀ i, z₁.on (inl i) ↔ velocity x.m a i = -1
  blank : ∀ i, ¬z₁.on (inr i)
  full : ∀ i, a i = .full → inl i ∈ Bound.solid (display x t) z₁
  order : z₁.Ordered (display x t)

namespace InForce
variable (w : InForce x a t c z₁)
include w

theorem hot (p : z₁.on (inl i)) : a i ≠ .off :=
  fun y => by have := (w.live _).mp p;rw [velocity_zero.mpr y] at this;contradiction

theorem bare (p : z₁.on (inl i)) (r₀ : i ∉ t) :
    ∃ j, z₁.target (inl i) = inl j ∧ j ∉ t ∧ x.m j = x.m i ∧
      velocity x.m a j = 1 := by
  have e := w.order.assigned _ p
  have n := w.order.passive _ p
  cases h : z₁.target (inl i) with
  | inr j => simp [h,display,problem,Motion.head,r₀] at e
  | inl j =>
    rw [h] at n
    have q : j ∉ t := by
      intro u
      simp [h,display,problem,Motion.head,r₀,u] at e
    have y : x.m j = x.m i := by simpa [h,display,problem,Motion.head,r₀,q] using e
    refine ⟨j,rfl,q,y,?_⟩
    have e₀ : velocity x.m a j ≠ -1 := (w.live _).not.mp n
    have v₀ : a j ≠ .off := by rw [w.flow.same y];exact w.hot p
    exact ((velocity_cases x.m a j).resolve_left e₀).resolve_left (velocity_zero.not.mpr v₀)

end InForce

end SpanRun

end
end FastLDMI.Gliding
