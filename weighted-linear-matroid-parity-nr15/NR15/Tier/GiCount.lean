import NR15.Tier.GhEach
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


def billAt (D : Data F) (i : ℕ) :=
  if i ∈ D.active then 74 * D.demand i else 0

theorem zero_free (u : j < D.size) (v : j ∉ D.active) :
    issueLog solver D j = zeroLog F := by
  rw [issueLog]
  split
  next a =>
    rw [ite_eq_left (not_not.mp (fun d => v (Data.active_mem.mpr ⟨Data.live.mpr ⟨u,a⟩,d⟩)))]
  rfl

theorem sum_billAt (D : Data F) (w : Ready D) :
    ∑ i ∈ range D.size, billAt D i ≤ 74*D.changed.card := by
  have g : (range D.size).filter (fun i => i ∈ D.active) = D.active := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨mem_range.mpr (Data.live.mp (Data.active_mem.mp h).1).1,h⟩⟩
  unfold billAt
  rw [← sum_filter,g,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ w.demand

theorem sum_ledger (w : Ready D)
    (p : ∀ j ∈ D.active, Sizes (c * (74 * D.demand j)) (d * (74 * D.demand j))
      (issueLog solver D j)) :
    Sizes (c * (74 * D.changed.card)) (d * (74 * D.changed.card)) (archiveAll solver D) := by
  suffices ∀ k ≤ D.size, Sizes (c * ∑ i ∈ range k, billAt D i)
      (d * ∑ i ∈ range k, billAt D i) (archive solver D k) from
    (this _ le_rfl).mono (Nat.mul_le_mul_left _ (sum_billAt D w))
      (Nat.mul_le_mul_left _ (sum_billAt D w))
  intro k h
  induction k with
  | zero =>
    simp only [range_zero,sum_empty,mul_zero]
    exact Sizes.zero
  | succ k ih =>
    rw [sum_range_succ,Nat.mul_add,Nat.mul_add]
    refine (ih (Nat.le_of_succ_le h)).add ?_ (D.ids k).2.1
    by_cases g : k ∈ D.active
    · rw [billAt,ite_eq_left g]
      exact p _ g
    rw [billAt,ite_eq_right g,zero_free h g,mul_zero,mul_zero]
    exact Sizes.zero

theorem Prepared.ledger_size (t : Prepared D book α J side) (u : Glue.RowFirst n D.lit)
    (h : HotSolves solver) (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) (a : ∀ j ∈ D.active, D.cols j ≤ c) :
    Sizes (c * (74 * D.changed.card)) (D.cap * (74 * D.changed.card)) (archiveAll solver D) := by
  apply sum_ledger t.ready
  intro j p
  obtain ⟨b,e⟩ := Data.live.mp (Data.active_mem.mp p).1
  obtain ⟨_,_,_,f⟩ := t.focus b e
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact (f.size_each u h s w d₀ q p).mono (Nat.mul_le_mul_right _ (a _ p))
    (Nat.mul_le_mul_right _ (t.ready.cap p))

end NR53.Repair.Actual.Forest.Review
