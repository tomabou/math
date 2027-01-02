import NR15.Tier.GbCut
import NR15.Tier.HgIssue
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




def raised (x : Sparse.Input F) : Mem Bool :=
  tab false x.file.width fun i => decide (x.file.table.2 i ≠ x.2.2 i)

def receipt (x : Sparse.Input F) (y : Sparse.Stage F) (demand : ℕ) : NR15.Log.Ledger F :=
  NR15.Ruler.issue x.file y.1.1.1 x.spans y.1.1.2 (raised x) (8 * (demand:ℤ))

def zeroLog (F : Type) [Field F] : NR15.Log.Ledger F := (NR15.Log.blank F,NR15.Log.blank F)

def issueLog (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (j : ℕ) :=
  if D.accept j then
    if D.cool j then zeroLog F
    else receipt (localInput D j) (solver (localInput D j)) (D.demand j)
  else zeroLog F

def archive (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  scan (zeroLog F) fun j z => NR15.Log.ledger (D.ids j).2.1 z (issueLog solver D j)

def archiveAll (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  archive solver D D.size

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem raised_axis (i : Fin m) : raised (xp) i.val = true ↔ D.old n (e i) ≠ D.start n (e i) := by
  obtain ⟨_,_,l,t⟩ := f.task
  have q := f.input l t
  have r : (xp).file.width = m := q.extent.width
  rw [raised,tab_in _ _ (i.isLt.trans_eq r.symm),decide_eq_true_iff,← q.cost i,q.next,pad_axis]
  rfl

theorem archive_range (solver : Sparse.Input F → Sparse.Stage F) (t : j < k)
    (d : k ≤ j + D.blocks j) :
    archive solver D k = NR15.Log.ledger (D.ids j).2.1 (archive solver D j) (issueLog solver D j) := by
  induction k,t using Nat.le_induction with
  | base => rfl
  | succ k t ih =>
    have e : D.accept k ≠ true := f.slots.skipped f.ready.tagged f.root t d
    change NR15.Log.ledger _ (archive solver D k) (issueLog solver D k) = _
    rw [issueLog,ite_eq_right e,ih (Nat.le_of_succ_le d)]
    rfl

theorem archive_step (solver : Sparse.Input F → Sparse.Stage F) :
    archive solver D (j+D.blocks j) =
      NR15.Log.ledger (D.ids j).2.1 (archive solver D j) (issueLog solver D j) :=
  f.archive_range _ (Nat.lt_add_of_pos_right f.slots.pos) le_rfl

end Focus
end NR53.Repair.Actual.Forest.Review
