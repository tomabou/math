import BDMinors
import BDRaise

/-!
# Factoring independent coefficient matrices through fixed blocks
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
variable {n d : ℕ} {F Y Z : Type} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

def Factors (s : Update d n F Y Z) (B : Fin n → Y →ₗ[F] Z) : Prop :=
  ∀ x y, s.delta x y = ∑ i, x i • B i y

theorem Factors.eval {s : Update d n F Y Z} {B : Fin n → Y →ₗ[F] Z}
    (fac : Factors s B) (A : Y →ₗ[F] Z) (x : Point n F) :
    s.pencil A x = A + ∑ i, x i • B i := by
  apply LinearMap.ext
  intro y
  simp only [Update.pencil,LinearMap.add_apply,fac x y,LinearMap.sum_apply,
    LinearMap.smul_apply]

variable {I J K : Type} [Fintype I]
def pencilMatrix (A : Matrix J K F) (B : I → Matrix J K F) : Matrix J K (PencilRing I F) :=
  A.map MvPolynomial.C + ∑ i, (MvPolynomial.X i : PencilRing I F) • (B i).map MvPolynomial.C

def value (A : Matrix J K F) (B : I → Matrix J K F) (x : I → F) :=
  A + ∑ i, x i • B i

theorem pencil_at (A : Matrix J K F) (B : I → Matrix J K F) (x : I → F) :
    atPoint (pencilMatrix A B) x = value A B x := by
  ext i j
  simp [pencilMatrix,atPoint,value,Matrix.map_apply,Matrix.sum_apply,smul_eq_mul]

variable [Fintype J] [Fintype K] [DecidableEq K]

omit [Fintype I] [Fintype J] in
theorem rank_eq (M : Matrix J K F) : M.rank = rk (Matrix.toLin' M) := by
  rw [Matrix.toLin'_apply']
  rfl

omit [Fintype I] [Fintype J] in
theorem Factors.eval_rank {s : Update d n F (K → F) (J → F)}
    {B : Fin n → Matrix J K F} (fac : Factors s (fun i => Matrix.toLin' (B i)))
    (A : Matrix J K F) (x : Point n F) :
    (value A B x).rank = rk (s.pencil (Matrix.toLin' A) x) := by
  rw [rank_eq,fac.eval,value,map_add,map_sum]
  simp only [map_smul]

end BoundedRank
