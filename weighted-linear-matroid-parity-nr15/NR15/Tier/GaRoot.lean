import NR15.Tier.WpFocus
import NR15.Tier.SrCount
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


local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew


theorem component (d : Root α c γ b)
    (k : Kept (orderTag n κ).Known r₀ c α π P σ Y A) (u : RawAt α A J)
    (l : ∀ V, α.Closed (book.order V)) :
    ∃ T B, Kept (orderTag n κ).Known r₀ b γ π P σ T B ∧ RawAt γ B J ∧
      ∀ V, γ.Closed (book.order V) := by
  induction k with
  | void => cases d
  | pair i j k => cases d;exact ⟨_,_,.pair i j k,u,l⟩
  | raise y i j k m l₀ x r s a h =>
    cases d;exact ⟨_,_,.raise y i j k m l₀ x r s a h,u,l⟩
  | merge a b t p q =>
    have h := u.split a.taped.built.operator a.taped.built.confined b.taped.built.confined t
    cases d with
    | left x => exact p x h.1 (fun V => (l V).1)
    | right x => exact q x h.2 (fun V => (l V).2)
  | adjust _ o f t =>
    obtain ⟨T,B,w,h,r⟩ := t d u l
    exact ⟨T,B,.adjust w o (fun _ m => f _ (d.sub m)),h,r⟩

end NR53.Repair.Actual.Forest.Review
