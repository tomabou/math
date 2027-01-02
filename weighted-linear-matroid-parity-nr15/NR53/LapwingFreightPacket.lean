import NR53.LapwingFreightSupply

/-! All data for reconstruction and the corrected answer are computed by a single physical program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Shipment
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool

open NR53.Branched.Rescan.Period.Bound Restitch
open Projection

variable {K N₀ : ℕ} {slots : Slim.Start F}

variable {I : Type*} {a₀ : I → Settings} {z₀ : I → State F} {s₀ : I → Slim.Start F}
  {N₁ : I → ℕ} {v₀ : I → Ledger.Log F} {y₀ : I → Reentry F}
  {v : Ledger.Log F} {y : Reentry F} {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Hidden Blocks
variable {solver : Code F (Blocks.Task F) IDs} {c₁ : ℕ}

def correctedMask (a : Settings) (z : State F) (v : Ledger.Log F) (y : Reentry F)
    (solver : Code F (Blocks.Task F) IDs) (l : Answer) :=
  corrected a.1.2 l y.addr (output a z v y solver).2.1

def packet (a : Settings) (z : State F) (v : Ledger.Log F) (y : Reentry F)
    (solver : Code F (Blocks.Task F) IDs) (l : Answer) :=
  ((startData a z,(desk a z v y).blank),y,l,(output a z v y solver).2,
    correctedMask a z v y solver l)

set_option maxHeartbeats 1300000 in
theorem supply
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i))
    (g : ∀ i, Renew.Feed.Shelf (z₀ i).2 (a₀ i).2.1.1 (N₁ i) (s₀ i))
    (cap : δ ≤ 1/2)
    (h : ∀ i, permit (a₀ i) (z₀ i) (v₀ i) (y₀ i) solver c₁ (N₁ i) δ)
    (l : I → Answer) :
    Paced F (fun i => (Booking.original (a₀ i) (z₀ i) (s₀ i),(v₀ i,y₀ i,l i)))
      (fun i => packet (a₀ i) (z₀ i) (v₀ i) (y₀ i) solver (l i))
      (fun i => baseFee δ (a₀ i) (N₁ i)) (fun i => slow (N₁ i)) := by
  let t := fun i => baseFee δ (a₀ i) (N₁ i)
  let q := fun i => slow (N₁ i)
  let x := fun i => (Booking.original (a₀ i) (z₀ i) (s₀ i),(v₀ i,y₀ i,l i))
  have b : Budget t := fun i => start_budget (r i) p
  have u := Paced.input (F:=F) (a:=x) (T:=t) (Q:=q)
  have y := u.snd.snd.fst
  have a := (u.fst.pair (u.snd.fst.pair y)).seq (arrange p r g v₀ y₀)
  have m := a.seq (paid_return p r g cap h)
  have dim := u.fst.fst.fst.fst.snd
  have f := u.snd.snd.snd
  have v := (dim.pair (f.pair (y.fst.snd.fst.pair m.fst))).thenPaid
    (paid_corrected _ _ _ _ b (fun i => (entry_floor p (r i)).2.2.2.trans (cheap ..)))
  exact a.fst.pair (y.pair (f.pair (m.pair v)))

end NR53.Branched.Rescan.Period.Shipment
