import NR15.Tier.OgPool
import NR15.Tier.GfCell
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


def shoot (src : Moves F) (solver : Sparse.Input F → Sparse.Stage F)
    (D : Data F) (j : ℕ) (z : NR15.Log.Pair F) : NR15.Log.Pair F :=
  let r := hot_series solver D j
  (NR15.Reel.record src j z.1 (D.blocks j),NR15.Reel.record (future D.width r) 0 z.2 r.2.1.1)

def weave (src : Moves F) (solver : Sparse.Input F → Sparse.Stage F)
    (D : Data F) (j : ℕ) (z : NR15.Log.Pair F) :=
  if D.accept j then if D.cool j then z else shoot src solver D j z else z

def weaveTo (src : Moves F) (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  scan (NR15.Log.blank F) (weave src solver D)

def woven (src : Moves F) (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  weaveTo src solver D D.size

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem weave_interval (src : Moves F) (solver : Sparse.Input F → Sparse.Stage F)
    (t : j < k) (d : k ≤ j + D.blocks j) :
    weaveTo src solver D k = weave src solver D j (weaveTo src solver D j) := by
  induction k,t using Nat.le_induction with
  | base => rfl
  | succ k t ih =>
    have a : D.accept k ≠ true := f.slots.skipped f.ready.tagged f.root t d
    change weave src solver D k (weaveTo src solver D k) = _
    rw [weave,ite_eq_right a,ih (Nat.le_of_succ_le d)]

theorem weave_step (src : Moves F) (solver : Sparse.Input F → Sparse.Stage F) :
    weaveTo src solver D (j+D.blocks j) =
      if D.cool j then weaveTo src solver D j else shoot src solver D j (weaveTo src solver D j) := by
  rw [f.weave_interval _ _ (Nat.lt_add_of_pos_right f.slots.pos) le_rfl,weave,ite_eq_left f.accepted]

end Focus
end NR53.Repair.Actual.Forest.Review
