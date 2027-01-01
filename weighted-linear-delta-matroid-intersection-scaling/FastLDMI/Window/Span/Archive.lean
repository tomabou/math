import FastLDMI.Window.Span.Arc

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

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

theorem archive [DecidableEq K] (w : InForce x a t c z₁)
    (n : y.m = x.m) (s₀ : Stable x y a)
    (u₁ : Archive (display x t) (display x t) (C₁.plan z₁ (display x t)) r r₀)
    (C₂ : Clerk (H V) K) :
    Archive (display y t) (display y t) (C₂.plan z₁ (display y t)) r r₀ := by
  exact arc w n s₀ C₁.value C₂.value (C₁.grants z₁) (C₂.grants z₁) u₁

def desk (p₀ : Bank (H V) K) : Clerk (H V) K := ⟨p₀,p₀,0,fun _ => none⟩

theorem accurate (e : Flight.Begin P Y t c θ x M)
    (p : p₀.Serves (display x t) κ) : (desk p₀).Accurate x t κ := by
  refine ⟨p,by rw [steadyRelease e];exact p,(zero_drift e.cache).symm,?_⟩
  intro i _
  apply Filing.same
  cases i with
  | inl i => exact intact e.cache i
  | inr i => trivial

end SpanRun

end
end FastLDMI.Gliding
