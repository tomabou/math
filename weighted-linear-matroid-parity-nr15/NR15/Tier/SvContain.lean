import NR15.Tier.SvStretch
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

def Interior (g : Spin B) (L : Set I) :=
  ∀ i : Dir I, i.1 ∉ L → adj g (letter F i) = letter F i

theorem Interior.reverse {g : Spin B} (u : Interior g L) : Interior g.reverse L := by
  intro i e
  exact (congrArg (adj g.reverse) (u i e).symm).trans (adj_back g _)

theorem Interior.coords {g : Spin B} (u : Interior g L) (e : i.1 ∉ L) (p : P) :
    coef (adj g p) i = coef p i := by
  have m := cPair_adj g p (letter F (i.1,!i.2))
  rw [u (i.1,!i.2) e,pair_coef,pair_coef] at m
  simpa using m

theorem Interior.join {g : Spin B} {h : Spin E} (u : Interior g L) (v : Interior h J) :
    Interior (g.chain h) (L ∪ J) := by
  intro i e
  rw [adj_join g h,u _ (fun m => e (Or.inl m)),v _ (fun m => e (Or.inr m))]

theorem Interior.lift (e : v a = 1) (m : a ∈ L) (z : ∀ i ∉ L, A.val (axis F i) = 0)
    (u : ∀ i ∉ L, v i = 0) : Interior (lift_spin A a v e) L := by
  rintro ⟨i,_|_⟩ h <;> change i ∉ L at h <;>
    have q : a ≠ i := by rintro rfl; exact h m
  · rw [adj_lift]; apply Prod.ext
    · simp [letter]
    apply LinearMap.ext
    intro w
    have r := congrFun ((shear a v e).apply_symm_apply w) i
    rw [shear_apply,rebase_other q.symm] at r
    simpa [letter,coord] using r
  rw [adj_lift];simp only [letter,ite_true,z _ h,rebase_axis,add_zero,LinearMap.zero_comp]
  simp [offset,u i h,axis,q]

theorem Interior.bright (s : I → ℤ) (e : v a = 1) (m : a ∈ L)
    (z : ∀ i ∉ L, A.val (axis F i) = 0) (u : ∀ i ∉ L, v i = 0) :
    Interior (bright_spin s A e) L := by
  apply Interior.lift (A:=exactForm s A) (v:=atPrice s a v) (by simp [atPrice,e]) m
  · intro i g
    apply (Pi.basisFun F I).ext
    intro j
    rw [Pi.basisFun_apply]
    change (exactForm s A).val (axis F i) (axis F j) = 0
    rw [exactForm,matrix_at,tightMatrix,Matrix.of_apply]
    simp [z _ g]
  intro i g
  simp [atPrice,u i g]

end NR15.Radius
