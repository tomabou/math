import NR15.Tier.GdBooks
import NR15.Tier.GcMap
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


def earlier (D : Data F) (n j : ℕ) :=
  {i : Fin n | ∃ k < j, D.accept k = true ∧ D.mark k i.val = true}

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem disjoint_prefix : Disjoint (earlier D n j) (Set.range e) := by
  apply Set.disjoint_left.mpr
  rintro i ⟨k,t,a,u⟩ g
  have l : k ∈ D.used := Data.live.mpr ⟨t.trans f.slots.left,a⟩
  have r : j ∈ D.used := Data.live.mpr ⟨f.slots.left,f.accepted⟩
  exact Finset.disjoint_left.mp (f.ready.apart l r t.ne)
    (mem_filter.mpr ⟨mem_univ i,u⟩) (mem_filter.mpr ⟨mem_univ i,(f.order.domain i).mp g⟩)

theorem prefix_eq : earlier D n (j+D.blocks j) = earlier D n j ∪ Set.range e := by
  ext i
  constructor
  · rintro ⟨k,t,a,u⟩
    rcases lt_trichotomy k j with h|rfl|h
    · exact Or.inl ⟨k,h,a,u⟩
    · exact Or.inr ((f.order.domain _).mpr u)
    exact (f.slots.skipped f.ready.tagged f.root h t a).elim
  rintro (⟨k,h,a,m⟩|q)
  · exact ⟨k,h.trans_le (Nat.le_add_right _ _),a,m⟩
  exact ⟨j,Nat.lt_add_of_pos_right f.slots.pos,f.accepted,(f.order.domain _).mp q⟩

theorem times (solver : Sparse.Input F → Sparse.Stage F) :
    hot_shift solver D (b+γ.nodes) = hot_shift solver D b + offsetSize (hot_shift solver D) b γ := by
  have := (f.ready.hot_maps (solver:=solver)).1 (Nat.le_add_right b γ.nodes)
  unfold offsetSize
  omega

end Focus
end NR53.Repair.Actual.Forest.Review
