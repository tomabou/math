import NR15.Tier.KcApply
import NR15.Handoff.Twin
import NR15.Bank.Shelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}


def Block (d : ℕ) (A : Matrix (Fin n) (Fin n) F) :=
  A * restrictor n d F = restrictor n d F * A

theorem Block.mul (u : Block d A) (v : Block d B) : Block d (A*B) := by
  unfold Block at *
  rw [Matrix.mul_assoc,v,← Matrix.mul_assoc,u,Matrix.mul_assoc]

theorem Block.inv (u : Block d A) (a : IsUnit A) : Block d A⁻¹ := by
  have q := congrArg (fun M => A⁻¹ * M * A⁻¹) u
  have w := (Matrix.isUnit_iff_isUnit_det A).mp a
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ w,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_nonsing_inv _ w,Matrix.mul_one] at q
  exact q.symm

theorem of_lifted (u : Lifted d A B) : Block d A := by
  have e : restrictor n d F * restrictor n d F = restrictor n d F := by
    ext i j
    rw [restrictor,Matrix.mul_diagonal]
    by_cases h : i = j
    · subst i; simp
    simp [h]
  unfold Block
  calc
    _ = restrictor n d F * (A * restrictor n d F) := by rw [u.left,← Matrix.mul_assoc,e]
    _ = _ := by rw [← Matrix.mul_assoc,u.right,Matrix.mul_assoc,e]

theorem separated (u : ∀ i j, G i j ≠ 0 → (i.val < d ↔ j.val < d)) : Block d G := by
  ext i j
  rw [restrictor,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : G i j = 0
  · simp [h]
  simp only [u i j h,mul_comm]

def View (d : ℕ) (f : Mem F) (x : Fin n → F) :=
  ∀ i : Fin n, i.val < d → f i.val = x i

theorem View.eqn (v : View d f x) :
    trim n d f = restrictor n d F *ᵥ x := by
  ext i
  simp only [trim,restrictor,Matrix.mulVec_diagonal]
  split <;> simp_all [View]

theorem from_trim (u : Block d A) (h : View d f x)
    (p : trim n d g = A *ᵥ trim n d f) : View d g (A *ᵥ x) := by
  rw [h.eqn,Matrix.mulVec_mulVec,show A * restrictor n d F = _ from u,
    ← Matrix.mulVec_mulVec] at p
  intro i e
  simpa only [trim,restrictor,Matrix.mulVec_diagonal,ite_eq_left e,one_mul] using congrFun p i

end NR15.Transmit
