import NR15.Root.HiOrientation
import NR15.Root.HighLocal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tuning
open NR53.Wedge NR53.Wedge.Spin NR53.Skew
variable {F I : Type} [Field F] [DecidableEq I]
  {p q s t r f π : I → ℤ} {w b a : ℤ} {x y z g : Ext F (I → F)}
  {B D E G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {A H : Form F (I → F)} {X Y Z W : List I}
  {P Q : FamilyOut F I} {α : Spin.Structure I} {k : Bool} {i j : I}
variable [Fintype I]
  {M N : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {u v d : ℤ} {P' : FamilyOut F I}

variable {δ : Gap I}


def Located (δ : Gap I) (α : Spin.Structure I) := ∀ i j, α.together i j → δ.val i j = 0

def Bounded (δ : Gap I) (p : I → ℤ) (A : Form F (I → F)) :=
  ∀ i j, A.val (axis F i) (axis F j) ≠ 0 → δ.val i j ≤ p i + p j

def Sides (s : I → ℤ) := ∀ i, s i = 1 ∨ s i = -1

def Lipschitz (δ : Gap I) (f : I → ℤ) := ∀ i j, f j ≤ f i + δ.val i j

theorem Sides.reversed (h : Sides s) (X : List I) : Sides (twist X s) := by
  intro i
  have g := h i
  rw [twist]; split <;> omega

theorem Lipschitz.neg (h : Lipschitz δ f) : Lipschitz δ (-f) := by
  intro i j
  rw [Pi.neg_apply,Pi.neg_apply,δ.symm]
  have := h j i
  omega

theorem from_site (δ : Gap I) (i : I) : Lipschitz δ (δ.val i) :=
  fun j k => δ.tri i j k

theorem Lipschitz.adjust (a : Lipschitz δ f) (b : Bounded δ p A) (v : Legal p s A)
    (w : Sides s) : Legal (p+s*f) s A := by
  intro i j h
  have g := (v _ _ h).2
  refine ⟨?_,g⟩
  have y := a i j
  have z := a j i
  rw [δ.symm j i] at z
  have o := b i j h
  rw [Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
  rcases w i with e|e
  · rw [e,show s j = -1 by omega,one_mul,neg_one_mul]; omega
  rw [e,show s j = 1 by omega,one_mul,neg_one_mul]
  omega

theorem Lipschitz.fixed (a : Lipschitz δ f) (b : Located δ α) : FixedOn α f := by
  intro i j h
  have r := b _ _ h
  have t := a i j
  have u := a j i
  rw [δ.symm j i] at u
  omega

theorem Bounded.outer (d : Bounded δ p A) (α : Spin.Structure I) :
    Bounded δ p (outerBlock α A) := by
  intro i j h
  rw [outer_at] at h
  split at h
  · exact d _ _ h
  contradiction

end Tuning
end NR15.Root.High
