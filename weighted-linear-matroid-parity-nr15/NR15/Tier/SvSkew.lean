import NR15.Tier.SvForms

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


theorem Germ.dual {x y : F} {a b : ℤ} (g : Germ x y a b) : Germ x y (-b) (-a) := by
  refine ⟨fun t => by have := g.1 t;omega,?_⟩
  rw [g.2]
  exact if_congr (by omega) rfl rfl

theorem Germ.add {x y z t : F} {a b : ℤ} (g : Germ x y a b)
    (h : Germ z t a b) : Germ (x+z) (y+t) a b := by
  refine ⟨fun u => ?_,?_⟩
  · by_cases r : x = 0
    · apply h.1
      rwa [r,zero_add] at u
    exact g.1 r
  rw [g.2,h.2]
  split <;> simp

theorem germ_axis (s : I → ℤ) (i j : I) :
    Germ (axis F i j) (axis F i j) (s j) (s i) := by
  rcases eq_or_ne i j with rfl|e
  · simp
  simp [axis,e,e.symm]

theorem germ_offset (q : Allowed s w a v) (i j : I) :
    Germ (offset a v i * axis F a j) (offset a (atPrice s a v) i * axis F a j)
      (s j) (s i) := by
  rcases eq_or_ne j a with rfl|e
  · rw [show axis F j j = 1 by simp [axis],mul_one,mul_one]
    refine ⟨fun t => (q.coeff _ t).1,?_⟩
    rcases eq_or_ne j i with rfl|g
    · simp [atPrice,offset]
    simp [atPrice,offset,axis,g,g.symm]
  simp [axis,e,e.symm]

theorem degree_shear (q : Allowed s w a v) (e : v a = 1) (r : atPrice s a v a = 1) :
    Degree s s (adj (changed (shear _ _ e))) 0 (adj (changed (shear _ _ r))) := by
  apply degree
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> simp [slot,phase,coef,letter,adj_change,coord]
  · rw [shear_symm,shear_symm]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
    exact ((germ_axis s i j).add (germ_offset q i j).neg).dual
  rw [shear_apply,shear_apply,rebase_axis,rebase_axis]
  exact (germ_axis s j i).add (germ_offset q j i)

end NR15.Radius
