import NR15.Tier.SvMirror

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}


def Germ (x y : F) (a b : ℤ) :=
  (x ≠ 0 → a ≤ b) ∧ y = if a = b then x else 0

theorem degree {g : Spin B} {q : Spin E}
    (u : ∀ i j, Germ (slot (adj g) i j) (slot (adj q) i j) (phase t i) (phase s j)) :
    Degree s t (adj g) 0 (adj q) := by
  constructor
  · intro i j
    simpa only [add_zero] using (u i j).1
  intro i j
  simpa only [add_zero] using (u i j).2

@[simp] theorem Germ.zero (a b : ℤ) : Germ (0:F) 0 a b := by simp [Germ]

@[simp] theorem Germ.same (x : F) (a : ℤ) : Germ x x a a := by simp [Germ]

theorem Germ.neg {x y : F} {a b : ℤ} (g : Germ x y a b) : Germ (-x) (-y) a b := by
  refine ⟨fun t => g.1 (fun k => t (by rw [k,neg_zero])),?_⟩
  rw [g.2]
  split <;> simp

theorem degree_pair (q : Legal s w A) :
    Degree s s (adj (paired A)) 0 (adj (paired (exactForm s A))) := by
  apply degree
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;>
    simp [slot,phase,coef,letter,adj_pair,coord,axis,Pi.single_apply]
  · rcases eq_or_ne i j with rfl|u
    · simp
    simp [u,u.symm]
  · change Germ (A.val (axis F j) (axis F i)) ((exactForm s A).val (axis F j) (axis F i)) _ _
    refine ⟨fun t => by have := (q _ _ t).1;omega,?_⟩
    rw [exactForm,matrix_at,tightMatrix,Matrix.of_apply]
    exact if_congr (by omega) rfl rfl
  rcases eq_or_ne i j with rfl|u
  · simp
  simp [u,u.symm]

end NR15.Radius
