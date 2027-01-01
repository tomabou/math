import FastLDMI.Window.Tiles.Top

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

variable {p : Ship.Packet V K} {m : ℕ} {γ ε : ℝ}
  {A₀ : Matrix (Fin p.box.n) (Fin p.box.n) K}

def small (p : Ship.Packet V K) : Store V K :=
  view p.box.into p.box.out p.answer.2.1

def attachTo (v : Axis V) (C : Finset V) (p : Ship.Packet V K)
    (z : Store V K) : Result (Store V K) :=
  if h : 0 < p.box.n then
    let y := forest v C (small p)
    let r := weld v p.box.ax h p.box.out p.box.into C z y.value p.answer.2.2
    ⟨r.value,y.cost+r.cost+steps [
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.write]⟩
  else ⟨z,steps [.read,.read,.read,.jump,.write]⟩

def attach (v : Axis V) (p : Ship.Packet V K) (z : Store V K) : Result (Store V K) :=
  attachTo v p.area p z

theorem attach_ok
    (a : p.area = C) (q : Boxes.Safe C p.box)
    (w : IsUnit A₀.det) (u : Flight.Action A₀ κ p.answer.2.2)
    (s : Alt z.B) (t : v.len+1 ≤ N) (o : p.box.n+1 ≤ N)
    (d : C.Nonempty) (b : Ready P (· ∈ C) n (small p) L) :
    let y := (forest v C (small p)).value
    Ready P (· ∈ C) n y L ∧
    Welded (· ∈ C) z y (attach v p z).value (implant (· ∈ C) p.box.into A₀) ∧
    (attach v p z).cost ≤ 5000*N*(C.card+1)+(v.len/C.card+1)*κ := by
  have k := q.1
  have h : 0 < p.box.n := by rw [k];exact card_pos.mpr d
  obtain ⟨c,r⟩ := forest_ok v b
  let y := forest v C (small p)
  let g := weld v p.box.ax h p.box.out p.box.into C z y.value p.answer.2.2
  have j : g.cost ≤ 500*N*(C.card+1)+(v.len/C.card+1)*κ := by
    have f : g.cost ≤ 500*N*(p.box.n+1)+(v.len/p.box.n+1)*κ := weld_cost u k t o
    rwa [k] at f
  unfold attach
  rw [a,attachTo,dif_pos h]
  refine ⟨c,welded u q.2 w s,?_⟩
  change (forest v C (small p)).cost+g.cost+60 ≤ _
  have e := Nat.mul_le_mul_right (C.card+1) t
  ring_nf at e r j ⊢
  omega

end Tiles

end
end FastLDMI.Gliding
