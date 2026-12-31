import NR53.InitLabPeriodBoundaries
import NR53.InitLabPeriodCertified

/-! Record-level conditions needed to inherit both the current distance budget and the local real-page bounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)}

namespace Bound

def Footprint (H : ℕ) (x : Refill.File F) (j : Fin n) (K : Set (Fin n)) :=
  ((Bands.rows (Hubs.side (small n x.rows)) K).erase j).card + 2 ≤ H

def Spare (n D t H : ℕ) (x : Refill.File F) (mask : Mem Bool) :=
  ∀ k < x.count, ∀ (j : Fin n) (K : Set (Fin n)), j ∈ K → x.pin n (k+1) j = j →
    (∀ i, Selected x n k i ↔ i ∈ K) → (∀ i ∈ K, mask i.val ≠ true) →
    ¬TwoAxes K → 4*D+t < through (x.pile n x.count j) (x.pile n (k+1) j).2.1 →
    Footprint H x j K

structure Distance (n D t : ℕ) (x : Refill.File F) (mask : Mem Bool) (len : Mem ℕ) : Prop where
  upper : ∀ i : Fin n, mask i.val = true →
    pathLength (x.pile n x.count i) (x.pile n x.count i).2.1 ≤ 4*D+t
  lower : ∀ i : Fin n, mask i.val = true →
    4*D < pathLength (x.pile n x.count i) (x.pile n x.count i).2.1 + len i.val + t

theorem row_bill (u : Footprint H x j L) :
    (Bands.rows (Hubs.side (small n x.rows)) L).card + 1 ≤ H := by
  unfold Footprint at u
  have a := Finset.card_le_card (Finset.subset_insert j
    (Bands.rows (Hubs.side (small n x.rows)) L))
  have b := Finset.card_insert_le j
    ((Bands.rows (Hubs.side (small n x.rows)) L).erase j)
  rw [Finset.insert_erase_eq_insert] at b
  omega

structure LedgerView (x : Refill.File F) (τ : Reprice.Task (Ordinary.Name m S) n)
    (name : Mem ℕ) (b : Addr) (v : Fast.Ranges) (root : Fin n → Fin n)
    (mask : Mem Bool) (L : Set (Fin n)) : Prop where
  spread : Spread x name τ b root
  fits : Slim.Fits (binder x m name b v)
  visible : ∀ i ∈ L, mask i.val ≠ true → Recording.label τ (root i) = Recording.label τ i
  record : ∀ k < x.count, ∀ j K, K ⊆ L → j ∈ K → x.pin n (k+1) j = j →
    (∀ i, Selected x n k i ↔ i ∈ K) → (∀ i ∈ K, mask i.val ≠ true) →
    CertifiedAt x τ name b k j K

end Bound

end NR53.Branched.Rescan.Period
