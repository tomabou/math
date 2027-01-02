import NR15.Contact.Rotate
import NR15.Flag.Auxiliary
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

def glue (w : ℕ) (Z : ℕ → Fin n → F) (j : Fin (n+w)) :=
  Fin.addCases (motive:=fun _ => Fin n → F) (fun i => Pi.single i 1)
    (fun k => Z k.val) j
def carrier (w : ℕ) (Z : ℕ → Fin n → F) :=
  Matrix.of (fun i j => glue w Z j i)

@[simp] theorem old (i : Fin n) : glue w Z (Fin.castAdd w i) = Pi.single i 1 := by simp [glue]
@[simp] theorem extra (i : Fin w) : glue w Z (Fin.natAdd n i) = Z i.val := by simp [glue]

theorem eval (i j : Fin (n+w)) :
    table A (carrier w Z) i j = glue w Z i ⬝ᵥ A *ᵥ glue w Z j := by
  rw [table,Matrix.mul_assoc]
  change _ = ∑ k, glue w Z i k * (∑ l, A k l * glue w Z j l)
  simp only [mul_apply,carrier,of_apply,transpose_apply]

theorem oo (i j : Fin n) :
    table A (carrier w Z) (Fin.castAdd w i) (Fin.castAdd w j) = A i j := by
  rw [eval,old,old,single_dotProduct,one_mul,mulVec_single_one];rfl
theorem ox (i : Fin n) (j : Fin w) :
    table A (carrier w Z) (Fin.castAdd w i) (Fin.natAdd n j) = (A *ᵥ Z j.val) i := by
  rw [eval,old,extra,single_dotProduct,one_mul]
theorem xo (i : Fin w) (j : Fin n) :
    table A (carrier w Z) (Fin.natAdd n i) (Fin.castAdd w j) = (Z i.val ᵥ* A) j := by
  rw [eval,extra,old,dotProduct_mulVec,dotProduct_single,mul_one]
theorem xx (i j : Fin w) :
    table A (carrier w Z) (Fin.natAdd n i) (Fin.natAdd n j) = Z i.val ⬝ᵥ A *ᵥ Z j.val := by
  rw [eval,extra,extra]

def away (X : List (Fin n)) (w : ℕ) (Z : ℕ → Fin n → F) :=
  ∀ j < w, ∀ i ∈ X, Z j i = 0

theorem batch (q : away X w Z) : Batch (carrier w Z) (Fin.castAdd w) X := by
  constructor
  · intro i j h
    exact Fin.ext (congrArg (fun a : Fin (n+w) => a.val) h)
  · intro i k
    simp [carrier,Pi.single_apply]
  · intro i hi j
    refine Fin.addCases ?_ ?_ j
    · intro k e
      have g : k ≠ i := fun w => e (congrArg _ w)
      simp [carrier,Ne.symm g]
    · intro k _
      simp [carrier,q _ k.isLt i hi]


end NR15.Contact
