import FastLDMI.Window.Span.Desk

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

theorem solid_eq (n : y.m = x.m) :
    Bound.solid (display y t) z₁ = Bound.solid (display x t) z₁ := by
  have k : (display y t).hub = (display x t).hub := by simp [display,problem,n]
  ext j; simp [Bound.solid,Bound.Solid,k]

include w p e e₀ u₁ j₁ b₀

theorem replenish :
    Promised (display y t) (refresh a₁ y.m y.q ρ t) y t F r (Reporter.tariff b) := by
  have s₀ := stable p e e₀
  have p₁ := w.later p s₀
  have fr := frontier p₁ (calm p e e₀ u₁) p.beginAt
  have acc := accurate p.beginAt (Reporter.serves t b₀)
  have v := acc.booked fr
  rw [steadyRelease p.beginAt] at v
  refine ⟨⟨v,Total.draft acc fr,?_,source_key _ _,compass j₁.ready.compass.inj⟩,?_⟩
  · exact ⟨archive w p.names s₀ j₁.ready.before.archive _,
      j₁.ready.before.source,fun _ _ h => by simp [refresh,Clerk.burst,desk] at h⟩
  intro i h
  rw [solid_eq p.names]
  exact j₁.marked i h

end SpanRun

end
end FastLDMI.Gliding
