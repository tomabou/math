import NR15.Tier.WdRenew
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}


open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}


variable {budget init σ : Fin n → ℤ} {file₀ : Refill.File F}
open NR15.Radius


def ReverseAt (s : Raise.Batch F) (g : Fin n → Fin n) (P Q : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, D⁻¹ i j ≠ 0 → Q j ≤ P i + pulseAt s g i

theorem ReverseAt.before [NeZero n] (b : ReverseAt s g Q π D)
    (v : Carries P Q C) (u : Internal g C) (w : (∑ i, P i) = ∑ i, Q i) :
    ReverseAt s g P π (D*C) := by
  unfold ReverseAt
  rw [Matrix.mul_inv_rev]
  intro i j z
  obtain ⟨k,r,l⟩ := mul_trace z
  have d := internal_inverse u i k r
  rw [pulse_same s d]
  exact (b k j l).trans (add_le_add (v.inverse w i k r) le_rfl)

theorem ReverseAt.window (b : ReverseAt s g P Q D) (w : Carries P Q D)
    (v : IsUnit D) :
    NR15.Radius.Window P Q D (8 * (s.run.changed.card:ℤ)) := by
  refine ⟨v,?_,?_⟩
  · intro i j t
    exact (w i j t).trans (le_add_of_nonneg_right (by positivity))
  exact fun i j t => (b i j t).trans (add_le_add le_rfl (pulse_small s g i))

end NR53.Repair.Actual.Middle
