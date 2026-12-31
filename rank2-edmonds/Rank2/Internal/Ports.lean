import Rank2.Internal.Basic

/-! Canonical injections and coordinate projections for the width-two blocks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open scoped Matrix

variable {m : ℕ} {K I J : Type} [Field K]

def port (i : Fin m) : Matrix (Line m) (Fin 2) K :=
  (1 : Mid m K).submatrix id (Prod.mk i)

def pin (i : Fin m) : Mid m K := port (K := K) i * (port (K := K) i)ᵀ

theorem port_mul (i : Fin m) (A : Matrix (Line m) J K) :
    (port i)ᵀ * A = A.submatrix (Prod.mk i) id := by
  ext l j
  simp [Matrix.mul_apply, port, Matrix.one_apply, ite_mul]

theorem mul_port (A : Matrix I (Line m) K) (i : Fin m) :
    A * port i = A.submatrix id (Prod.mk i) := by
  ext l j
  simp [Matrix.mul_apply, port, Matrix.one_apply, mul_ite]

theorem pin_eq (i : Fin m) :
    (pin i : Mid m K) = Pencil.scales (fun j => if j = i then 1 else 0) := by
  ext ⟨p,l⟩ ⟨q,k⟩
  simp [pin, port, Matrix.mul_apply, Pencil.scales, Matrix.diagonal_apply, Matrix.one_apply,
    ite_and, mul_ite]
  split_ifs <;> simp_all

theorem row_eq (a : Left m K) (i : Fin m) : row a i = a * port i := by
  rw [mul_port]; rfl
theorem col_eq (b : Right m K) (i : Fin m) : col b i = (port i)ᵀ * b :=
  (port_mul i _).symm
theorem block_eq (B : Mid m K) (i j : Fin m) :
    block B i j = (port i)ᵀ * B * port j := by
  rw [port_mul, mul_port]; rfl

variable (a : Left m K) (B : Mid m K) (b : Right m K) (i j k l : Fin m)

theorem pin_direct : (a * pin (K := K) i * b) () () = direct a b i := by
  simp only [direct,pin,row_eq,col_eq,Matrix.mul_assoc]
theorem pin_hit : (a * pin (K := K) i * B * pin (K := K) j * b) () () = hit a B b i j := by
  simp only [hit,pin,row_eq,col_eq,block_eq,Matrix.mul_assoc]
theorem pin_triple : (a * pin (K := K) i * B * pin (K := K) j * B * pin (K := K) k * b) () () =
    triple a B b i j k := by
  simp only [triple,pin,row_eq,col_eq,block_eq,Matrix.mul_assoc]
theorem pin_quadruple :
    (a * pin (K := K) i * B * pin (K := K) j * B * pin (K := K) k * B * pin (K := K) l * b) () () =
      quadruple a B b i j k l := by
  simp only [quadruple,pin,row_eq,col_eq,block_eq,Matrix.mul_assoc]

end Rank2.Internal
