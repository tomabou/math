import FastLDMI.Window.Signal.Expired

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Signal
open Cruise SpanRun Ride Flight Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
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

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

variable {σ : V → V} {j₀ k₀ : ℤ}

variable {o : Setup P Y x L t c θ} {s₀ : State (H V) K}
    {G : Notebook (H V) K} {p₂ : Keys (H V)} {U : Sheet (H V) K}
    {J₀ : Result (ResultOf V K)} {A₁ : Clerk (H V) K × (H V → Bool)}
    {β : MM.Bank} {ε γ : ℝ} {N : ℕ}

open Bound Cost
variable [DecidableEq K]

theorem tally (p : Gain.Transition F x y D)
    (h : 11*(Bound.expired a₂.clerk a₂.trace).card +
      2*Bound.growth E' (display y t) ≤ 15*Gain.fall x D y)
    (k : lostOn a₂.trace a₁.trace + lostOn a₁.trace a₂.trace +
      gained E E' a₁.trace a₂.trace + tickets E' a₂.trace ≤ tag E x t a₁) :
    lostOn a₂.trace a₁.trace + lostOn a₁.trace a₂.trace +
      gained E E' a₁.trace a₂.trace + Gain.events x y D +
      clock E' y t (Gain.full D) a₂ ≤ clock E x t F a₁ := by
  have u₁ := p.mass_le
  have u₂ := Gain.mass_bound (Gain.full D) y.m
  unfold clock tag at *
  unfold Gain.events at *
  omega

theorem counted (p : Forecast o E a₁ r (Reporter.tariff b) s₀ s G p₂ D U n)
    (w : Departure x t s P Y L D u c θ)
    (u₁ : ProperMotion P x t D)
    (v₀ : ∀ i, r i < d) (v₁ : Function.Injective r)
    (h : Reporter.Signed (stage P.mate x D u) t order (a₂.clerk,a₂.keep) b)
    (e : Relay.Results (display x t) (display (stage P.mate x D u) t) s r d
      U.entries a₂.trace a₂.cache)
    (m₀ : Watch.Marked E t a₁.trace F) :
    Accounting E (display (stage P.mate x D u) t) x (move P.mate x D u) t F D a₁ a₂ := by
  obtain ⟨j,δ₀,b₁⟩ := e.named
  have new := Total.after (X:=U) w v₀ u₁ e
  have fr := w.frontier v₀ v₁ δ₀
  change a₂.trace = tie s r d j at b₁
  rw [← b₁] at fr
  refine ⟨?_,solid_mono p.prepared.before p.result new,
    tally (Gain.state w.motion (keep_marks o p m₀ w)) (freshCharge w h fr)
      (reckon p.prepared.before p.result new)⟩
  rw [b₁]
  exact w.lowering v₀ j

end Signal

end
end FastLDMI.Gliding
