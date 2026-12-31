import Rank2.Forest.Frame
import Rank2.Forest.Ratio

/-! Rectangular rank-one updates of both the inverse of the augmented
basis and the coordinates of the full table. Each expression only uses
inner and outer products. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix

variable {I J U K : Type} [Field K] [Fintype I]
    {A B : Matrix I I K} {M : Matrix I J K}
    {w x : Matrix I Unit K} {v : Matrix Unit I K} {u : Matrix Unit J K}

def divisor (x : Matrix I Unit K) (v : Matrix Unit I K) :=
  1 + (v*x) () ()

def revise (x : Matrix I Unit K) (v : Matrix Unit I K) (N : Matrix I J K) :=
  N - (divisor x v)⁻¹ • (x * (v*N))

theorem revise_product (x : Matrix I Unit K) (v : Matrix Unit I K) (A : Matrix I I K)
    (N : Matrix I J K) : revise x v A * N = revise x v (A*N) := by
  rw [revise,revise,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc]

theorem add_outer (x : Matrix I Unit K) (v : Matrix Unit I K)
    (u : Matrix Unit J K) : x*u + x*((v*x)*u) = divisor x v • (x*u) := by
  ext i j
  rw [Matrix.add_apply,mul_unit,mul_unit,mul_unit,Matrix.smul_apply,smul_eq_mul,
    mul_unit,divisor]
  ring
variable [DecidableEq I]

theorem revise_core (h : divisor x v ≠ 0) :
    revise x v (1 + x*v) = 1 := by
  rw [revise,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc v,Matrix.mul_add,
    add_outer,inv_smul_smul₀ h,add_sub_cancel_right]

theorem revise_inverse (ha : A*B = 1) (h : divisor (A*w) v ≠ 0) :
    revise (A*w) v A * (B+w*v) = 1 := by
  rw [revise_product,Matrix.mul_add,ha,← Matrix.mul_assoc A]
  exact revise_core h

def step (L : Labels I J) (F : Data I J K) (w : Matrix I Unit K)
    (v : Matrix Unit I K) (u : Matrix Unit J K) : Data I J K :=
  let x := F.left*w
  ⟨L,revise x v F.left,revise x v (F.rows + x*u)⟩

variable {F : Data I J K} {L : Labels I J}

theorem Valid.step (h : Valid M F)
    (he : basis (M+w*u) L = basis M F.labels + w*v)
    (hn : divisor (F.left*w) v ≠ 0) :
    Valid (M+w*u) (Frame.step L F w v u) := by
  constructor
  · rw [Frame.step,he]
    exact revise_inverse h.transform hn
  · change revise (F.left*w) v F.left * (M+w*u) = _
    rw [revise_product,Matrix.mul_add,h.coordinates,← Matrix.mul_assoc F.left]
    rfl

def special (i : I) : Matrix Unit I K :=
  Matrix.of fun _ j => if j = i then 1 else 0

def basisCol (i : I) : Matrix I Unit K := (special i)ᵀ
def vector (M : Matrix I J K) (j : J ⊕ I) : Matrix I Unit K :=
  (fromCols M (1 : Matrix I I K)).submatrix id (fun _ => j)

def atCol (M : Matrix I J K) (j : J) : Matrix I Unit K :=
  M.submatrix id (fun _ => j)

omit [Fintype I] in
@[simp] theorem vector_real (M : Matrix I J K) (j : J) :
    vector M (.inl j) = atCol M j := rfl

omit [Fintype I] in
@[simp] theorem vector_unit (M : Matrix I J K) (i : I) :
    vector M (.inr i) = basisCol i := by
  ext j ⟨⟩
  simp [vector,basisCol,special,Matrix.one_apply]

theorem mul_basisCol (A : Matrix I I K) (i : I) :
    A * basisCol i = atCol A i := by
  ext j ⟨⟩
  simp [Matrix.mul_apply,basisCol,special,mul_ite,atCol]

theorem special_mul (i : I) (N : Matrix I J K) :
    special i * N = Space.atRow N i := by
  ext ⟨⟩ j
  simp [Matrix.mul_apply,special,ite_mul]

theorem current (M : Matrix I J K) (L : Labels I J) (i : I) :
    vector M (L i) = basis M L * basisCol i := by
  rw [mul_basisCol]
  rfl

theorem Valid.current (h : Valid M F) (i : I) :
    F.left * vector M (F.labels i) = basisCol i := by
  rw [Frame.current,← Matrix.mul_assoc,h.transform,Matrix.one_mul]

end Rank2.Forest.Frame
