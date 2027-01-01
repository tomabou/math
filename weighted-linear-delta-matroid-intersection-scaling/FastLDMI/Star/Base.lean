import LDMI.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Alternating star matrices

Each arm is incident to one hub. The vector of parameters contains
one harmless unused entry per hub. Indeterminates and the calculus
with them below will be used only for span and separation arguments.
-/

open Finset Matrix LDMI
open scoped Matrix
namespace FastLDMI.Star
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {A B : Matrix V V F} {x y : V → F} {i j : V}

abbrev Square (V F : Type) := Matrix V V F
abbrev unitVec (F : Type) [One F] [Zero F] (i : V) : V → F := Pi.single i 1

omit [Fintype V] in
theorem delta (i j : V) : unitVec F i j = if i = j then 1 else 0 := by
  simp [unitVec,Pi.single_apply,eq_comm]

@[simp] theorem unit_dot (i : V) (x : V → F) : unitVec F i ⬝ᵥ x = x i := by simp [unitVec]
@[simp] theorem dot_unit (i : V) (x : V → F) : x ⬝ᵥ unitVec F i = x i := by simp [unitVec]

omit [DecidableEq V] in
theorem alternating (h : Alt A) (x : V → F) : x ⬝ᵥ A *ᵥ x = 0 := h.quad x

omit [DecidableEq V] in
theorem alternate (h : Alt A) (x y : V → F) :
    x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  have q := alternating h (x+y)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    alternating h,alternating h,zero_add,add_zero] at q
  exact eq_neg_of_add_eq_zero_left q

omit [Fintype V] [DecidableEq V] in
theorem transposed (h : Alt A) : Aᵀ = -A := by
  ext i j
  exact h.skew j i

theorem alt_of_quad (h : ∀ x : V → F, x ⬝ᵥ A *ᵥ x = 0) : Alt A := by
  constructor
  · intro i
    simpa [unitVec,mulVec_single_one] using h (unitVec F i)
  · intro i j
    have q := h (unitVec F i + unitVec F j)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h,zero_add,add_zero] at q
    simpa [unitVec,mulVec_single_one] using eq_neg_of_add_eq_zero_left q

def J (F : Type) [Field F] (hub : V → V) (i : V) : Square V F :=
  vecMulVec (unitVec F i) (unitVec F (hub i)) -
    vecMulVec (unitVec F (hub i)) (unitVec F i)

theorem J_vec (hub : V → V) (i : V) (x : V → F) :
    J F hub i *ᵥ x = x (hub i) • unitVec F i - x i • unitVec F (hub i) := by
  ext j
  simp only [J,sub_mulVec,vecMulVec_mulVec,unit_dot,Pi.sub_apply,Pi.smul_apply,
    op_smul_eq_mul,smul_eq_mul,mul_comm]

theorem J_dot (hub : V → V) (i : V) (x y : V → F) :
    x ⬝ᵥ J F hub i *ᵥ y = x i * y (hub i) - x (hub i) * y i := by
  rw [J_vec,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_unit,dot_unit]
  simp [mul_comm]

theorem J_alt (hub : V → V) (i : V) : Alt (J F hub i) := by
  apply alt_of_quad
  intro x
  rw [J_dot]; ring

def pencil (hub : V → V) (z : V → F) : Square V F := ∑ i, z i • J F hub i

theorem pencil_vec (hub : V → V) (z x : V → F) :
    pencil hub z *ᵥ x = ∑ i, z i • (J F hub i *ᵥ x) := by
  simp [pencil,Matrix.sum_mulVec,Matrix.smul_mulVec]

theorem pencil_alt (hub : V → V) (z : V → F) : Alt (pencil hub z) := by
  refine alt_of_quad fun x => ?_
  rw [pencil_vec,dotProduct_sum]
  exact sum_eq_zero (fun i _ => by rw [dotProduct_smul,alternating (J_alt ..),smul_zero])

end FastLDMI.Star
