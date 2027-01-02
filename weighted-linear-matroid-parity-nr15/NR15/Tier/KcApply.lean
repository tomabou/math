import NR15.Tier.KbPay
import NR15.Tier.HgIssue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


variable {y : Fin n → F} {z : Log.Pair F} {d m : ℕ} {mode : Bool}
open NR15.Ruler

def forward (mode : Bool) (A : Matrix (Fin n) (Fin n) F) :=
  if mode then A⁻¹ else Aᵀ

def backward (mode : Bool) (A : Matrix (Fin n) (Fin n) F) :=
  if mode then A else (A⁻¹)ᵀ

theorem Acts.forward_eq (h : Acts mode A x y) (u : IsUnit A) :
    y = forward mode A *ᵥ x := by
  cases mode
  · exact Eq.symm h
  change A *ᵥ y = x at h
  change y = A⁻¹ *ᵥ x
  rw [← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul,Matrix.one_mulVec]
  exact (Matrix.isUnit_iff_isUnit_det _).mp u

theorem Acts.backward_eq (h : Acts mode A y x) (u : IsUnit A) :
    y = backward mode A *ᵥ x := by
  cases mode
  · change Aᵀ *ᵥ y = x at h
    change y = (A⁻¹)ᵀ *ᵥ x
    rw [← h,Matrix.mulVec_mulVec,← Matrix.transpose_mul,Matrix.mul_nonsing_inv,
      Matrix.transpose_one,Matrix.one_mulVec]
    exact (Matrix.isUnit_iff_isUnit_det _).mp u
  exact Eq.symm h

namespace Traces
variable (v : Traces d A z) (u : IsUnit A) (g : Grid F) (mode : Bool) (t : k < m)
include v u t

theorem act :
    data n (Log.act m mode z.1 g k) = forward mode A *ᵥ data n (g k) := by
  have q := v.width.act g mode t
  rw [v.equal] at q
  exact q.forward_eq u

theorem undo :
    data n (Log.undo m mode z.1 g k) = backward mode A *ᵥ data n (g k) := by
  have q := v.width.undo g mode t
  rw [v.equal] at q
  exact q.backward_eq u

theorem act_rows :
    trim n d (Log.act m mode z.2 g k) = forward mode A *ᵥ trim n d (g k) := by
  rw [trim_eq,trim_eq]
  exact (v.partialEq.apply (v.rows.act g mode t)).forward_eq u

theorem undo_rows :
    trim n d (Log.undo m mode z.2 g k) = backward mode A *ᵥ trim n d (g k) := by
  rw [trim_eq,trim_eq]
  exact (v.partialEq.apply (v.rows.undo g mode t)).backward_eq u

end Traces
end NR15.Log
