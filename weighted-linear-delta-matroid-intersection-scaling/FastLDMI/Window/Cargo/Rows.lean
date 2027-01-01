import FastLDMI.Window.Cargo.Shipment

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

/-- Store the hub entry explicitly so that all later references to a rate
or row occupy one cell. -/
def linear (v : Axis V) (m : V → V) (a : V → Star.Kind) (f : V → K) :=
  let z := Spool.fill v fun i => ⟨(cruise m a f).row i,steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩
  (⟨⟨m,a,z.value⟩,z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ : Result (Decision V K))

theorem linear_ok (v : Axis V) (m : V → V) (a : V → Star.Kind) (f : V → K) :
    (linear v m a f).value = cruise m a f ∧ (linear v m a f).cost ≤ 17+v.len*25 := by
  refine ⟨rfl,?_⟩
  exact (Nat.add_le_add_right (Spool.array v (cruise m a f).row 20) 10).trans (by omega)

def retainsRow (π : Plate V K) (i : V) : Bool :=
  match π.nodes (π.m i) with
  | .fork .. => true
  | _ => false

def pairs (v : Axis V) (π : Plate V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) :=
  let h := Spool.fill v fun i => ⟨Cruise.through π.m π.q f l i,
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.add,.add,.mul,.jump,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩
  let z := Spool.fill v fun i => ⟨instant π.m π.q f (l-1) i,
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.add,.add,.mul,.jump,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩
  let d := Spool.fill v fun i => ⟨if retainsRow π i then h.value i else z.value i,
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩
  let y := linear v π.m a h.value
  let u := linear v π.m a d.value
  (⟨(h.value,y.value,u.value),h.cost+z.cost+d.cost+y.cost+u.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ :
    Result ((V → K) × Decision V K × Decision V K))

theorem pairs_ok (v : Axis V) (x : Store V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) :
    let h := Cruise.through x.m x.q f l
    let z := instant x.m x.q f (l-1)
    let p := pairs v (plate x) a f l
    p.value = (h,cruise x.m a h,cruise x.m a (lastRow x h z)) ∧
    p.cost ≤ 200*(v.len+1) := by
  refine ⟨rfl,?_⟩
  let h := Cruise.through x.m x.q f l
  let z := instant x.m x.q f (l-1)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Spool.array v h 30) (Spool.array v z 30))
      (Spool.array v (lastRow x h z) 20)) (linear_ok v x.m a h).2)
        (linear_ok v x.m a (lastRow x h z)).2) 40)
  omega

end Cargo

end
end FastLDMI.Gliding
