import NR15.Tier.GdBooks
import NR15.Tier.GaProof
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



local notation "sizeAt" => offsetSize (hot_shift solver D) b γ
local notation "cutsAt" => cut (Prod.fst (Data.runs D)) j


structure Sizes (x y : ℕ) (z : NR15.Log.Ledger F) : Prop where
  old : z.1.1.1 ≤ x
  oldRows : z.1.2.1 ≤ y
  new : z.2.1.1 ≤ x
  newRows : z.2.2.1 ≤ y

variable {l₀ : NR15.Log.Ledger F} {s₀ : NR15.Log.Ledger F}

theorem Sizes.zero : Sizes 0 0 (zeroLog F) :=
  ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem Sizes.mono (p : Sizes k l l₀) (a : k ≤ c) (b : l ≤ d) : Sizes c d l₀ :=
  ⟨p.old.trans a,p.oldRows.trans b,p.new.trans a,p.newRows.trans b⟩

theorem Sizes.add (p : Sizes k l l₀) (q : Sizes c d s₀) (f : Mem ℕ) :
    Sizes (k+c) (l+d) (NR15.Log.ledger f l₀ s₀) :=
  ⟨(size_join ..).trans (Nat.add_le_add p.old q.old),
   (size_join ..).trans (Nat.add_le_add p.oldRows q.oldRows),
   (size_join ..).trans (Nat.add_le_add p.new q.new),
   (size_join ..).trans (Nat.add_le_add p.newRows q.newRows)⟩

theorem Focus.size_each (f : Focus D book α J side j γ b (D.ids j) e)
    (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) (z : j ∈ D.active) :
    Sizes (D.cols j * (74 * D.demand j)) (D.height j * (74 * D.demand j)) (issueLog solver D j) := by
  obtain ⟨_,τ,G₀,_,y₁,y₂,_,H,H',b₀⟩ := f.resolution u h s w d₀ q
  obtain ⟨_,_,g⟩ := NR15.Ruler.issued y₁ y₂ f.order.bound f.raised_axis b₀
  have v := Data.demand_pos z
  have a : (8*Λ+10).toNat ≤ 74 * D.demand j := by omega
  have r : D.cols j = m := f.order.size
  rw [issueLog,ite_eq_left f.accepted,ite_eq_right (Data.active_mem.mp z).2,r]
  exact ⟨g.old.trans (Nat.mul_le_mul_left m a),g.oldRows.trans (Nat.mul_le_mul_left _ a),
    g.new.trans (Nat.mul_le_mul_left m a),g.newRows.trans (Nat.mul_le_mul_left _ a)⟩

end NR53.Repair.Actual.Forest.Review
