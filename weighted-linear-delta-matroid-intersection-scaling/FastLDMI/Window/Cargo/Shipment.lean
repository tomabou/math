import FastLDMI.Window.Cargo.Visible

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cargo
open Cruise SpanRun Ride
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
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

variable [DecidableEq K]

def payload (τ : Carry.Ledger V K) (a₁ : Papers (H V) K) (t : Finset V)
    (π : Plate V K) (f : V → K) : Cab V K :=
  let w := blend τ f
  ⟨π,w,refresh a₁ π.m π.q (w.now π.m) t⟩

def shipment (x y : Store V K) (f : V → K) (l : ℤ) (y₀ : Cab V K) (t : Finset V) :=
  payload y₀.ledger y₀.doc t (plate y) (Cruise.through x.m x.q f l)

variable (w : InForce x a t c y₀.doc.trace)
    (p : Route P Y t c θ x a f l y M)
    (e : Calm x a) (e₀ : Respects (-x.q) x.q x.B)
    (u₁ : 0 ≤ l) (j₁ : Ready b Y R t order d x (display x t) F y₀)
    (v₁ : ∀ i, i ∈ F ↔ a i = .full)
    (z₀ : y = sailing P.mate x a f l)

include w p e e₀ u₁ j₁ v₁ z₀

theorem delivered :
    Ready b Y R t order d y (display y t) F (shipment x y f l y₀ t) := by
  have y₂ := due p v₁ j₁.paid
  have y₃ := masked p j₁.mask
  refine ⟨rfl,y₂,y₃,?_,replenish w p e e₀ u₁ j₁.promises (y₂.current y₃)⟩
  intro i u h
  have y₄ := j₁.visible i u h
  rw [p.names]
  change Deep Y order d _ _ _ ((blend y₀.ledger (Cruise.through x.m x.q f l)).read x.m)
  by_cases l₀ : l = 0
  · have p₁ : y = x := by rw [z₀,l₀,sailing,if_pos rfl]
    rw [p₁,l₀,p.chosen.zero,read p.flow.fixed,identity]
    exact y₄
  have h₀ := congrArg Store.nodes z₀
  rw [sailing,if_neg l₀] at h₀
  exact visible (P:=P) p.flow h₀ ((v₁ i).not.mp h) (p.chosen.saved l) y₄

end Cargo

end
end FastLDMI.Gliding
