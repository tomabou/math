import FastLDMI.Window.Cargo.Rows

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

def fork (v : Axis V) (π : Plate V K) (a : V → Star.Kind) (A : Matrix V V K)
    (g : V → K) (l : ℤ) :=
  Spool.fill v fun i =>
    let p := match a i with
    | .off => π.nodes i
    | .pin => shorter l (π.nodes i)
    | .full => Grove.prolong A g l (π.nodes i)
    (⟨p,steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.mul,.add,.write,
      .read,.read,.read,.read,.read,.read,.add,.add,.write,.write,
      .write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩ : Result (Twig V K))

theorem fork_ok (v : Axis V) (mate : V → V) (x : Store V K) (a : V → Star.Kind)
    (f g : V → K) (l : ℤ) :
    let A := leaf mate x (cruise x.m a f)
    let w := Grove.row x (cruise x.m a (lastRow x f g))
    let p := fork v (plate x) a A w l
    p.value = knit mate x a f g l ∧
    p.cost ≤ 7+v.len*65 :=
  ⟨rfl,Spool.array v (knit mate x a f g l) 60⟩

def forge (v : Axis V) (mate : V → V) (π : Plate V K)
    (a : V → Star.Kind) (f : V → K) (l : ℤ) :=
  let h := pairs v π a f l
  let r := Motor.matrix v mate π h.value.2.1
  let e := Motor.normal v π h.value.2.2
  let n := fork v π a r.value e.value l
  let q := Motor.prices v π h.value.2.1 l
  let y := if l = 0 then π else (⟨π.m,q.value,n.value⟩ : Plate V K)
  (⟨(y,h.value.1),h.cost+r.cost+e.cost+n.cost+q.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.jump,.write,.write,.write,.write]⟩ : Result (Plate V K × (V → K)))

end Cargo

end
end FastLDMI.Gliding
