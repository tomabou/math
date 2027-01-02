import NR53.WideLabHiddenTicket
import NR53.DelayPaced

/-! Paced entry to a period and the sharper estimate when the width dominates padding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}

open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}

open Replace.Passage

variable {N U : ℕ} {w : ι → Flip.Board F} {n₀ r₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {a₀ : ι → Tables}

variable {m ℓ₀ c d₀ : ℕ}

variable {η : ℕ} {η₀ N₀ : ι → ℕ}

theorem paid_entry (e : 0 < δ) (t : δ ≤ 1/2)
    (q : ∀ i, Ticket (n₀ i) (r₀ i) (η₀ i) (N₀ i) (y₀ i) (a₀ i) (w i)) :
    Paid F (fun i => (Uncut.thin (y₀ i),a₀ i,w i))
      (fun i => project (y₀ i) (a₀ i) (w i))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  refine (paid_ticket e q).grow 10000000000000000 (fun i => ?_)
  have p := (q i).positive
  rw [← plain_rate _ p,Nat.cast_ofNat]
  exact (port_bound e t (pow_pos p _)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (WideChoice.use_plain ..) (sq_nonneg _)) (by norm_num))

theorem paced_entry (e : 0 < δ) (t : δ ≤ 1/2)
    (q : ∀ i, Ticket (n₀ i) (r₀ i) (η₀ i) (N₀ i) (y₀ i) (a₀ i) (w i))
    (Q : ι → ℕ) :
    Paced F (fun i => (Uncut.thin (y₀ i),a₀ i,w i))
      (fun i => project (y₀ i) (a₀ i) (w i))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) Q :=
  (paid_entry e t q).paced Q

end Hidden
end NR53.Branched.Rescan.Period
