import NR15.Tier.OhSpan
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


namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem old_section (a : Alike κ D.file.tape (μ₀)) : Content e κ b γ.nodes := by
  apply Content.rest a
  refine ⟨?_,?_⟩
  · rw [← f.slots.last]
    exact f.ready.directory.indexed.partition.upper f.slots.room
  intro k p i r
  obtain ⟨_,_,_,y,_⟩ := f.ready.kept
  obtain ⟨_,_,g⟩ := f.root.tape y
  exact f.full.size.subset
    (g.taped.span.inside _ (Nat.le_add_right _ k) (Nat.add_lt_add_left p _) i r)

theorem new_section (iss : Issuer F) (h : HotSolves solver) (t : D.cool j ≠ true) :
    Content e (patch).1.1 (newAt) (sizeAt) := by
  have p := f.hot_cover (solver:=solver)
  obtain ⟨q,y⟩ := f.hot_stored iss h t
  refine ⟨by rw [f.hot_length];exact p.room,?_⟩
  intro k a i w
  exact q.tape.internal k (a.trans_eq y) i w

theorem old_equal (a : Alike κ D.file.tape (μ₀)) (t : D.cool j = true) :
    NR15.Reel.full n κ b γ.nodes = NR15.Reel.full n D.file.tape b γ.nodes := by
  apply Content.cold a (f.old_section a)
  intro i r
  exact not_not.mpr (f.cold t i (f.full.size.symm.subset r))

theorem new_equal (t : D.cool j = true) :
    NR15.Reel.full n (patch).1.1 (newAt) (sizeAt) = NR15.Reel.full n D.file.tape b γ.nodes := by
  have z := f.hot_cover (solver:=solver)
  have g := f.hot_length (solver:=solver)
  rw [f.hot_large t] at z g
  rw [g.trans f.copied.2]
  exact full_copies (z.copy f.copied.1)

end Focus
end NR53.Repair.Actual.Forest.Review
