import FastLDMI.Window.Span.Credit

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
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable [DecidableEq K]

variable (w : InForce x a t c a₁.trace)
    (p : Route P Y t c θ x a f l y M)
    (e : Calm x a) (e₀ : Respects (-x.q) x.q x.B)
    (u₁ : 0 ≤ l) (j₁ : Promised (display x t) a₁ x t F r (Reporter.tariff b))
    (b₀ : Motor.Probes ρ y.B (Carry.price b))

include w p u₁

theorem reserve :
    Bound.reserve (display y t) a₁.trace a₁.cache (augmented y.q (c-l)) ≤
    Bound.reserve (display x t) a₁.trace a₁.cache (augmented x.q c) := by
  have k : (display y t).hub = (display x t).hub := by simp [display,problem,p.names]
  apply Nat.add_le_add (balance w p u₁)
  simp only [Bound.tickets,Bound.roots,k,solid_eq p.names,le_refl]

theorem funded (ρ : V → V → Result K) (κ : ℕ) :
    fund (display y t) (refresh a₁ y.m y.q ρ t) y t (c-l) κ ≤
      fund (display x t) a₁ x t c κ := by
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (reserve w p u₁)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [refresh,one]
  unfold Total.effort Bound.reopens
  omega

end SpanRun

end
end FastLDMI.Gliding
