import NR53.DuoFactor
import NR53.FoldShear

/-! Interpret a four-entry product on the ambient space. Columns outside the component are fixed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}
variable {R S : Four F}

def operate (i j : I) (R : Four F) (v : I → F) (k : I) :=
  if k = i then R.1.1*v i + R.1.2*v j else
  if k = j then R.2.1*v i + R.2.2*v j else v k

def wire (i j : I) (c : F) := axis F i + c • axis F j

theorem wire_valid (ne : i ≠ j) (c : F) : wire i j c i = 1 := by simp [wire,axis,ne]

theorem wire_cross (ne : i ≠ j) (c : F) : wire i j c j = c := by simp [wire,axis,ne.symm]

theorem wire_off (c : F) (g : k ∉ ({i,j} : Set I)) : wire i j c k = 0 := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at g
  simp [wire,axis,g.1,g.2]

theorem wire_eq (ne : i ≠ j) (h : v i = 1) (u : ∀ k ∉ ({i,j} : Set I), v k = 0) :
    v = wire i j (v j) := by
  ext k
  by_cases g : k ∈ ({i,j} : Set I)
  · rcases (show k = i ∨ k = j from g) with rfl|rfl
    · rw [h,wire_valid ne]
    · rw [wire_cross ne]
  rw [u k g,wire_off _ g]

theorem rebase_value (ne : i ≠ j) (h : v i = 1) (u : ∀ k ∉ ({i,j} : Set I), v k = 0)
    (x : I → F) : rebase i v x i = x i + v j*x j := by
  rw [rebase_same,wire_eq ne h u,wire_cross ne,wire,add_dotProduct,smul_dotProduct,
    axis_dot,axis_dot,smul_eq_mul]

theorem operate_left (ne : i ≠ j) (h : v i = 1) (u : ∀ k ∉ ({i,j} : Set I), v k = 0)
    (x : I → F) (R : Four F) :
    rebase i v (operate i j R x) = operate i j (upper (v j) R) x := by
  ext k
  by_cases r : k = i
  · subst k
    rw [rebase_value ne h u]
    simp [operate,ne.symm,upper];ring
  rw [rebase_other r]
  simp [operate,r,upper]

theorem operate_right (ne : i ≠ j) (h : v j = 1) (u : ∀ k ∉ ({i,j} : Set I), v k = 0)
    (x : I → F) (R : Four F) :
    rebase j v (operate i j R x) = operate i j (lower (v i) R) x := by
  ext k
  by_cases r : k = j
  · subst k
    rw [rebase_value ne.symm h (by rw [Set.pair_comm];exact u)]
    simp [operate,ne.symm,lower];ring
  rw [rebase_other r]
  simp [operate,r,lower]
end Fold
end Spin
end NR53.Wedge
