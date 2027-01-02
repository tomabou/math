import NR15.Tier.AbStorm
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


open NR15.Hull
open NR15
local notation "strip₀" => hot_series solver D
local notation "prefix₀" => Splice.form n (hot_series solver D)


variable {cell : Fin n → Fin n}

theorem Prepared.paid_rows (t : Prepared D book α J side)
    (s : ∀ i ∈ α.zone, (univ.filter fun j => cell j = cell i ∧ D.lit j.val = true).card ≤ b)
    (x : Fin n) : (paidRows D cell x D.size).card ≤ b := by
  by_cases h : (paidRows D cell x D.size).Nonempty
  · obtain ⟨i,l⟩ := h
    obtain ⟨_,⟨k,c,v,g⟩,r,_⟩ := mem_filter.mp l
    obtain ⟨γ,z,e,f⟩ := t.focus c v
    have y : i ∈ γ.zone := f.full.size ▸ (f.order.domain i).mpr g
    apply le_trans _ (s i (f.root.sub y))
    apply card_le_card
    intro j a
    obtain ⟨m,_,e,y⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨m,e.trans r.symm,y⟩
  rw [not_nonempty_iff_eq_empty.mp h,card_empty];exact Nat.zero_le _

theorem Prepared.height_hits (t : Prepared D book α J side)
    (iss : Issuer F) (h : HotSolves solver)
    (c : ∀ i k, α.together i k → cell i = cell k)
    (s : ∀ i ∈ α.zone, (univ.filter fun j => cell j = cell i ∧ D.lit j.val = true).card ≤ b)
    (good : Splice.Sound n (patch).1)
    (e : ∀ t < (patch).1.1.1, ∀ i ∈ Old.area n (patch).1.1 t,
      cell i = cell (Old.pin n (patch).1.1 t))
    (x : Fin n) :
    ((range (patch).1.2.1.1).filter fun u =>
      cell (Old.pin n (patch).1.1 (Runs.tip (patch).1.2.1 u)) = x ∧
      Reel.flagged (patch).1.1 (μ₀) (Runs.tip (patch).1.2.1 u)).card ≤ 6*b := by
  apply le_trans (Hull.routedDepth_bound good e _ _)
  rw [t.hot_strip]
  exact (t.routed_prefix iss h c x le_rfl).trans (Nat.mul_le_mul_left _ (t.paid_rows s x))

end NR53.Repair.Actual.Forest.Review

