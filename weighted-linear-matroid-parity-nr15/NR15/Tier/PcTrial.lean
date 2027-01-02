import NR15.Tier.PaBoot
import NR15.Tier.PbContent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew

open NR15.Log NR15.Filtered
variable {G G' : Matrix (Fin n) (Fin n) F} {op : Sparse.Diagonal F}
  {A₀ B₀ : Matrix (Fin m) (Fin m) F} {H H' : Form F (Fin m → F)}
  {κ' : Replace.Packet F}
local notation "patch" => hot_output solver D
local notation "newAt" => hot_shift solver D b
local notation "P₀" => Old.replay τ (Sparse.Input.file (xp)) H
local notation "P₁" => Old.replay τ (page (yp)) H'
local notation "check" => checkpoints (Prod.fst (Sparse.Input.spans (xp)))

open NR15.Reel

local notation "sizeAt" => offsetSize (hot_shift solver D) b γ
local notation "cutsAt" => cut (Prod.fst (Data.runs D)) j

open NR53.Repair.Actual.Middle.Transit
variable {ls ls' : NR15.Log.Pair F} {src : Moves F}
local notation "piece" => hot_series solver D j


namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem old_record (r : NR15.Reel.Bundle n κ D.runs.1 src) (a : Alike κ D.file.tape (μ₀))
    (p : Orderly n κ) (ls : NR15.Log.Book F) :
    (NR15.Reel.record src j ls (D.blocks j)).1 ≤ ls.1 + D.blocks j * m ∧
    (NR15.Log.Valid n ls → NR15.Log.Valid n (NR15.Reel.record src j ls (D.blocks j)) ∧
      product n (NR15.Reel.record src j ls (D.blocks j)) =
        product n ls * NR15.Reel.full n κ b γ.nodes) := by
  refine ⟨r.consumed (f.old_section a |>.lives p) f.slots.room f.slots.first.ge
    f.slots.last.le,?_⟩
  intro v
  have y := r.track f.slots.room v
  rw [f.slots.first,f.slots.last,Nat.add_sub_cancel_left] at y
  exact y

theorem new_record (iss : Issuer F) (h : HotSolves solver) (t : D.cool j ≠ true)
    (p : Orderly n (patch).1.1) (s : Sane n (patch).1.1) (ls : NR15.Log.Book F) :
    let r := piece
    let z := NR15.Reel.record (future D.width r) 0 ls r.2.1.1
    z.1 ≤ ls.1 + r.2.1.1 * m ∧
    (NR15.Log.Valid n ls → NR15.Log.Valid n z ∧
      product n z = product n ls * NR15.Reel.full n (patch).1.1 (newAt) (sizeAt)) := by
  let r := piece
  have y := f.hot_cover (solver:=solver)
  have g : NR15.Reel.Bundle n r.1 r.2.1 (future n r) :=
    future_bundle (f.ready.hot_item iss h f.slots.left) y s
  have v : Lives e r.1 0 r.1.1 := by
    refine covered_lives p y ?_
    intro o a
    exact (f.new_section iss h t).2 o (a.trans_eq f.hot_length.symm)
  dsimp only
  rw [f.ready.width]
  have l : 0+r.2.1.1 ≤ r.2.1.1 := by omega
  refine ⟨g.consumed v l (Nat.zero_le _) (by rw [Nat.zero_add,g.cuts.last,Nat.zero_add]),?_⟩
  intro w
  have q := g.track l w
  rw [Nat.zero_add,g.cuts.last,g.cuts.zero,Nat.sub_zero] at q
  rw [f.hot_length,full_cover y]
  exact q

end Focus
end NR53.Repair.Actual.Forest.Review
