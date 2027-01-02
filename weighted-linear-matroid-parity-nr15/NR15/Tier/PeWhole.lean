import NR15.Tier.PdBuffered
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


def Partial (D : Data F) (solver : Sparse.Input F → Sparse.Stage F)
    (G : Matrix (Fin n) (Fin n) F) (κ : Replace.Packet F) (src : Moves F) (j : ℕ) :=
  let c := cut D.runs.1 j
  let z := hot_shift solver D c
  Buffered (earlier D n j) G (NR15.Reel.full n κ 0 c)
    (NR15.Reel.full n (hot_output solver D).1.1 0 z) (weaveTo src solver D j)

namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem buffered (iss : Issuer F) (h : HotSolves solver)
    (a : Alike κ D.file.tape (μ₀))
    (r : NR15.Reel.Bundle n κ D.runs.1 src)
    (p : Orderly n κ) (p' : Orderly n (patch).1.1) (s : Sane n (patch).1.1)
    (q : BasisMove book G) (y : ∀ i, Line (patch).2.2 G i) :
    Buffered (earlier D n D.size) G (NR15.Reel.full n κ 0 κ.1)
      (NR15.Reel.full n (patch).1.1 0 (patch).1.1.1) (woven src solver D) := by
  suffices w : Partial D solver G κ src D.size by
    unfold Partial at w
    dsimp only at w
    have d : cut D.runs.1 D.size = κ.1 := t.directory.indexed.partition.last.trans a.size.symm
    rw [d,show hot_shift solver D κ.1 = _ from
      ((congrArg (hot_shift solver D) a.size).trans (t.hot_maps (solver:=solver)).2.2)] at w
    exact w
  apply t.combine
  · unfold Partial
    rw [t.directory.indexed.partition.zero]
    dsimp only
    rw [(t.hot_maps (solver:=solver)).2.1]
    exact Buffered.blank
  intro m _ γ j b e f z
  unfold Partial at z ⊢
  dsimp only at z ⊢
  rw [f.slots.first] at z
  rw [f.prefix_eq,f.weave_step,f.slots.last,f.times,full_add,full_add]
  exact f.buffered iss h a r p p' s q y z

end Prepared
end NR53.Repair.Actual.Forest.Review
