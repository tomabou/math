import FastLDMI.Window.Cargo.Export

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

def shift (v : Axis V) (τ : Carry.Ledger V K) (f : V → K) :=
  let g := Spool.fill v fun i => ⟨f i + τ.f i,steps [
      .read,.read,.read,.read,.read,.read,.read,.add,.write,.write]⟩
  (⟨⟨τ.s,g.value⟩,g.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Carry.Ledger V K))

theorem shift_ok (v : Axis V) (τ : Carry.Ledger V K) (f : V → K) :
    (shift v τ f).value = blend τ f ∧ (shift v τ f).cost ≤ 17+v.len*15 := by
  refine ⟨rfl,?_⟩
  exact (Nat.add_le_add_right (Spool.array v (f+τ.f) 10) 10).trans (by omega)

def freight (v : Axis V) (u₀ : Axis (H V)) (t : Finset V) (y₀ : Cab V K)
    (π : Plate V K) (f : V → K) :=
  let k := shift v y₀.ledger f
  let j := Reporter.setup u₀ π.m π.q (k.value.now π.m) t
  let d := Ride.blank u₀ j.value
  let g : Papers (H V) K := {d.value with trace := y₀.doc.trace,cache := y₀.doc.cache}
  (⟨⟨π,k.value,g⟩,k.cost+j.cost+d.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.write,.write,.write,.write,.write,.write,.write]⟩ : Result (Cab V K))

theorem freight_ok (v : Axis V) (u₀ : Axis (H V)) (t : Finset V) (y₀ : Cab V K)
    (π : Plate V K) (f : V → K) :
    let p := freight v u₀ t y₀ π f
    p.value = payload y₀.ledger y₀.doc t π f ∧ p.cost ≤ 300*(v.len+1) := by
  obtain ⟨a₁,b₁⟩ := shift_ok v y₀.ledger f
  obtain ⟨a₂,b₂⟩ := Reporter.setup_ok u₀ π.m π.q ((blend y₀.ledger f).now π.m) t
  obtain ⟨a₃,b₃⟩ := blank_ok u₀ (Reporter.view π.m π.q ((blend y₀.ledger f).now π.m) t)
  have l : u₀.len = v.len+v.len := by rw [u₀.length_eq,v.length_eq];simp [H]
  simp only [freight,a₁,a₂,a₃,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

end Cargo

end
end FastLDMI.Gliding
