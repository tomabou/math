import NR15.Tier.GfCell
import NR15.Tier.GePrefix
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


def Assembled (D : Data F) (solver : Sparse.Input F → Sparse.Stage F)
    (G : Matrix (Fin n) (Fin n) F) (j : ℕ) :=
  let c := cut D.runs.1 j
  let z := hot_shift solver D c
  let μ := fun i : Fin n => D.old n i ≠ D.start n i
  Grouped (earlier D n j) D.file.rows G
    (NR15.Reel.full n D.file.tape 0 c)
    (NR15.Reel.full n (hot_output solver D).1.1 0 z)
    (marked D.file.tape μ 0 c)
    (marked (hot_output solver D).1.1 μ 0 z)
    (archive solver D j)

namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem gathered (u : Glue.RowFirst n D.lit) (iss : Issuer F) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) (y : BasisMove book G)
    (a : ∀ i, Line (patch).2.2 G i) :
    Assembled D solver G D.size := by
  apply t.combine
  · unfold Assembled
    rw [t.directory.indexed.partition.zero]
    dsimp only
    rw [(t.hot_maps (solver:=solver)).2.1]
    exact Grouped.empty
  intro m _ γ j b e f z
  have p := f.local_cell u iss h s w d₀ q y a
  have c := f.indices rfl s
  unfold Assembled at z ⊢
  dsimp only at z ⊢
  rw [f.slots.first] at z
  rw [f.prefix_eq,f.archive_step,f.slots.last,f.times,full_add,full_add,marked_add,marked_add]
  exact z.append p f.disjoint_prefix f.order.index.forward c

theorem overall (v : Assembled D solver G D.size) :
    Grouped (earlier D n D.size) D.file.rows G
      (NR15.Reel.full n D.file.tape 0 D.file.count)
      (NR15.Reel.full n (patch).1.1 0 (patch).1.1.1)
      (marked D.file.tape (μ₀) 0 D.file.count)
      (marked (patch).1.1 (μ₀) 0 (patch).1.1.1)
      (archiveAll solver D) := by
  unfold Assembled at v
  have h : cut D.runs.1 D.size = D.file.count := t.directory.indexed.partition.last
  dsimp only at v
  rw [h,(t.hot_maps (solver:=solver)).2.2] at v
  exact v

end Prepared
end NR53.Repair.Actual.Forest.Review
