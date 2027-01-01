import FastLDMI.Window.Span.Contacts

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
namespace InForce
variable (w : InForce x a t c z₁)
include w


theorem belongs (p : z₁.on (inl i)) (q : ¬z₁.on (inl j))
    (h : (display x t).hub (inl j) = (display x t).hub (inl i)) :
    velocity x.m a j = 1 := by
  have A : x.m j = x.m i := by
    by_cases r₀ : i ∈ t <;> by_cases u₁ : j ∈ t <;>
      simp [display,problem,Motion.head,r₀,u₁] at h
    all_goals rw [h]
  have n : a j ≠ .off := by rw [w.flow.same A];exact w.hot p
  exact ((velocity_cases _ _ _).resolve_left ((w.live _).not.mp q)).resolve_left
    (velocity_zero.not.mpr n)

theorem activeLabel (p : z₁.on (inl i)) (r₀ : z₁.on (inl j)) (n : ¬z₁.on (inl k))
    (e : (display x t).hub (inl k) = (display x t).hub (inl j))
    (s₀ : Stable x y a) :
    (display y t).B (inl i) (inl k) = (display x t).B (inl i) (inl k) :=
  s₀ i k ((w.live i).mp p) (w.belongs r₀ n e)

variable {α η ξ : H V}

theorem listens (p : z₁.on α) (r₀ : z₁.on η) (n : ¬z₁.on ξ)
    (e : (display x t).hub ξ = (display x t).hub η) (s₀ : Stable x y a) :
    (display y t).B α ξ = (display x t).B α ξ := by
  cases α with
  | inr i => exact (w.blank i p).elim
  | inl i =>
    cases η with
    | inr j => exact (w.blank j r₀).elim
    | inl j =>
      cases ξ with
      | inr k => simp [display,problem,Motion.extend]
      | inl k => exact w.activeLabel p r₀ n e s₀

theorem row (p : z₁.on η) (n : ¬z₁.on ξ)
    (e : (display x t).hub ξ = (display x t).hub η) (s₀ : Stable x y a)
    (b₀ : Option (H V)) (g : 0 < z₁.rank b₀) :
    Trace.row (display y t) ξ b₀ = Trace.row (display x t) ξ b₀ := by
  cases b₀ with
  | none => rfl
  | some i => exact congrArg Neg.neg (w.listens g p n e s₀)

end InForce

end SpanRun

end
end FastLDMI.Gliding
