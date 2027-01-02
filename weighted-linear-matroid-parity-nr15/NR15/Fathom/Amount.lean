import NR15.Fathom.PaidMass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}


def allowance (N H : ℕ) := (H*H+1:ℝ) * (3 * coin N)

structure Pays (n N H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) : Prop where
  width : n ≤ N
  len : κ.1 ≤ N
  rows : D.1 ≤ H*H
  log : D.1 ≤ N

namespace Pays
variable (v : Pays n N H κ D)

theorem start (v : Hull.Permit n d N H Q κ D p₀ m) : Pays n N H κ D :=
  ⟨v.space.cols,v.space.length,v.space.tall,v.space.count⟩

theorem enough (N H : ℕ) : 3 * coin N ≤ allowance N H := by
  have := coin_pos N
  apply le_mul_of_one_le_left (by linarith)
  simp; positivity

theorem reduced (v : Hull.Permit n d N H Q κ D p₀ m) (b : 0 ≤ δ) :
    allowance N H ≤ (6:ℕ) * Spur.price δ N H Q := by
  rw [allowance,Nat.cast_ofNat,add_mul,one_mul]
  linarith only [v.ceiling b,v.cost b]

theorem budget (N H : ℕ) : 1 ≤ allowance N H :=
  le_trans (by linarith [coin_pos N]) (enough ..)

include v

theorem expense :
    (D.1 + 1:ℝ) * (3 * coin N) ≤ allowance N H := by
  have p := coin_pos N
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact add_le_add_left (by exact_mod_cast v.rows) _

theorem outer :
    (D.1:ℝ)*coin N ≤ allowance N H := by
  have p := coin_pos N
  exact (mul_le_mul (by simp) (by linarith) (by linarith) (by positivity)).trans v.expense

theorem stock :
    (n:ℝ) + κ.1 + 1 ≤ 2 * coin N := by
  linarith only [base_nat v.len,show (n:ℝ)+1 ≤ coin N from
    (add_le_add_left (Nat.cast_le.mpr v.width) _).trans (base_le _),
    show (κ.1:ℝ) ≤ coin N from (base_nat v.len).trans (base_le _)]

theorem inner :
    (κ.1:ℝ) * logFactor D.1 ≤ allowance N H := by
  have y : (κ.1:ℝ) * logFactor D.1 ≤ coin N := by
    rw [coin,mul_comm (logFactor N:ℝ)]
    exact mul_le_mul (base_nat v.len) (Nat.cast_le.mpr (logFactor_mono v.log))
      (by positivity) (by unfold base;positivity)
  exact y.trans ((by linarith [coin_pos N] : coin N ≤ 3*coin N).trans (enough ..))
end Pays


end NR15.Fathom
