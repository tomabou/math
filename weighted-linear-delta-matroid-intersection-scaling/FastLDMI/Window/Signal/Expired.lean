import FastLDMI.Window.Signal.Meter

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

theorem expired (h : Reporter.Signed z t order A₁ b)
    (w : Frontier z t z₁) :
    (Bound.expired A₁.1 z₁).card ≤ (Motor.opened z).card := by
  obtain ⟨a,k,e,-⟩ := h.files
  apply le_trans (b:=((Motor.opened z).image (Sum.inl (β:=V))).card) _ card_image_le
  apply card_le_card
  intro i r₀
  have m := mem_filter.mp r₀
  have v := m.2
  have q := h.accurate
  have f : A₁.1.past.hub i = i :=
    q.past.hub ▸ Total.fixed_source q w i (on.mp m.1) v
  rw [Clerk.burst,f,e] at v
  cases i with
  | inr i => contradiction
  | inl i =>
    apply mem_image_of_mem
    by_contra r
    simp [Reporter.pages,k.asleep r] at v

variable (w : Departure x t s P Y L D u c θ)
include w

theorem freshCharge (h : Reporter.Signed (stage P.mate x D u) t order A₁ b)
    (u₂ : Frontier (stage P.mate x D u) t z₁) :
    let e := display (stage P.mate x D u) t
    let y := move P.mate x D u
    11*(Bound.expired A₁.1 z₁).card + 2*Bound.growth e (display y t) ≤ 15*Gain.fall x D y := by
  have u₁ := expired h u₂
  have p := Gain.burst w.motion
  rw [Reporter.exposed w.motion] at p
  have l := Gain.growth_le w.motion t
  unfold Arbor.advance at l
  rw [← Reporter.shown w.motion] at l
  dsimp only
  omega

end Signal

end
end FastLDMI.Gliding
