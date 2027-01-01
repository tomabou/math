import FastLDMI.Window.Cargo.Freight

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

variable {π : Plate V K}

variable [DecidableEq K]

def ship (v : Axis V) (u₀ : Axis (H V)) (mate : V → V) (t : Finset V)
    (y₀ : Cab V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) :=
  let j := forge v mate y₀.top a f l
  let k := freight v u₀ t y₀ j.value.1 j.value.2
  (⟨k.value,j.cost+k.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Cab V K))

theorem ship_ok (v : Axis V) (u₀ : Axis (H V)) (mate : V → V) (t : Finset V)
    (p : y₀.top = plate x) (a : V → Star.Kind) (f : V → K) (l : ℤ) :
    let k := ship v u₀ mate t y₀ a f l
    k.value = shipment x (sailing mate x a f l) f l y₀ t ∧ k.cost ≤ 1040*(v.len+1) := by
  obtain ⟨a₁,b₁⟩ := forge_ok v mate x a f l
  obtain ⟨a₂,b₂⟩ := freight_ok v u₀ t y₀ (plate (sailing mate x a f l)) (Cruise.through x.m x.q f l)
  simp only [ship,p,a₁,a₂,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

variable (w : InForce x a t c y₀.doc.trace)
    (p : Route P Y t c θ x a f l y M)
    (e : Calm x a) (e₀ : Respects (-x.q) x.q x.B)
    (u₁ : 0 ≤ l) (j₁ : Ready b Y R t order d x (display x t) F y₀)
    (v₁ : ∀ i, i ∈ F ↔ a i = .full)
    (z₀ : y = sailing P.mate x a f l)

include w p e e₀ u₁ j₁ v₁ z₀

theorem complete (v : Axis V) (u₀ : Axis (H V)) (κ : ℕ) :
    let k := ship v u₀ P.mate t y₀ a f l
    Ready b Y R t order d y (display y t) F k.value ∧
    k.value.ledger.operator y.m =
      (Carry.pending x.m (Cruise.through x.m x.q f l)).forward * y₀.ledger.operator x.m ∧
    spent v.len b κ k.value = spent v.len b κ y₀ ∧
    k.cost + capital b (display y t) y t (c-l) k.value ≤
      1040*(v.len+1) + capital b (display x t) x t c y₀ := by
  obtain ⟨h,v₀⟩ := ship_ok v u₀ P.mate t j₁.top a f l
  rw [← z₀] at h
  dsimp only
  rw [h]
  refine ⟨delivered w p e e₀ u₁ j₁ v₁ z₀,?_,rfl,
    Nat.add_le_add v₀ (funded w p u₁ _ _)⟩
  rw [p.names]
  exact operator p.flow.fixed _ _

end Cargo

end
end FastLDMI.Gliding
