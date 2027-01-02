import NR15.Root.VaultRead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}

def invert (D : Factors F) (s : Stack) (n : ℕ) := Elim.invert s.1 (scanIds D s n)

def transposed (D : Factors F) (s : Stack) (n : ℕ) :=
  let G := (invert D s n).2
  let C := rectangle s.1 s.1 fun i j => -G j i
  Rect.multiply C (scanRows D s n) s.1 s.1 n

def factor (D : Factors F) (s : Stack) (n : ℕ) :=
  Bands.transpose s.1 n (transposed D s n)

abbrev Product (F : Type) := Grid F × Grid F × Grid F

def build (D : Factors F) (s : Stack) (n : ℕ) : Product F :=
  ((invert D s n).2,factor D s n,scanRows D s n)


variable {φ : Fin s.1 ≃ ↥Q}
variable (d : Ordered e Q s φ) (v : Visible D e K S)
    (q₀ : Q ⊆ S) (b₀ : Scope e S n)
include d v q₀ b₀

theorem Ordered.row (a : Fin s.1) (p : i ∈ S) :
    scanRows D s n a.val (e i) = K (φ a) i := by
  rw [scan_cell D a.isLt (b₀ _ p),d.value a]
  exact v _ (q₀ (φ a).property) _ p

theorem Ordered.scan :
    NR53.block s.1 s.1 (scanIds D s n) = (Schur.block K Q).submatrix φ φ := by
  ext i j
  change scanIds D s n i.val j.val = K (φ i) (φ j)
  rw [scanIds,rectangle_in _ i.isLt j.isLt,d.value j,d.row v q₀ b₀ i (q₀ (φ j).property)]

theorem Ordered.inv (x : Nonsingular K Q) :
    NR53.block s.1 s.1 (invert D s n).2 = (Schur.block K Q)⁻¹.submatrix φ φ := by
  have u := (Elim.invert_spec s.1 (scanIds D s n))
  rw [d.scan v q₀ b₀,Matrix.inv_submatrix_equiv] at u
  exact u.2 (u.1.mpr ((Matrix.isUnit_submatrix_equiv φ φ).mpr
    (regular_iff.mp (nonsingular_iff.mp x))))

theorem Ordered.factor (x : Nonsingular K Q) (a₀ : Alt K) (p : i ∈ S) (a : Fin s.1) :
    Vault.factor D s n (e i) a.val = Schur.left K Q i (φ a) := by
  rw [Vault.factor,Bands.transpose,rectangle_in _ (b₀ _ p) a.isLt,
    transposed,Rect.multiply_in a.isLt (b₀ _ p),Schur.left,Matrix.mul_apply]
  rw [← Equiv.sum_comp φ]
  exact sum_congr rfl fun j _ => by
    rw [rectangle_in _ a.isLt j.isLt,d.row v q₀ b₀ j p,
      show (invert D s n).2 j.val a.val = (Schur.block K Q)⁻¹ (φ j) (φ a) from
        congrFun (congrFun (d.inv v q₀ b₀ x) j) a]
    rw [neg_mul,mul_comm,← mul_neg,a₀.entry,neg_mul_neg]
    rfl

end NR15.Root.Vault
