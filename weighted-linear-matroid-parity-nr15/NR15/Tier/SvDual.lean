import NR15.Tier.SvAtom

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

variable {i j k : Dir I}

def actLin (x : D) : P →ₗ[F] D :=
  ⟨⟨fun q => act q x,fun a b => act_add a b x⟩,fun b q => act_smul b q x⟩

def pairLin (p : P) : P →ₗ[F] F :=
  ⟨⟨fun q => cPair p q,fun a b => cPair_add _ _ _⟩,fun b q => cPair_smul _ _ _⟩

def cov (f : D →ₗ[F] F) (x : D) : P :=
  ∑ i : Dir I, f (act (letter F (i.1,!i.2)) x) • letter F i

theorem coef_cov (f : D →ₗ[F] F) (x : D) (j : Dir I) :
    coef (cov f x) j = f (act (letter F (j.1,!j.2)) x) := by
  change takeAt j _ = _
  rw [cov,map_sum]
  simp [takeAt,coef_letter]

theorem cov_spec (f : D →ₗ[F] F) (x : D) (p : P) :
    cPair (cov f x) p = f (act p x) := by
  change pairLin _ _ = (f.comp (actLin x)) _
  rw [expand p,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  change _ • cPair _ _ = _ • f (act _ _)
  rw [pair_coef,coef_cov]
  simp only [Bool.not_not]

theorem Guard.cov (k : Guard M x) (f : D →ₗ[F] F) :
    act (M (Radius.cov f x)) x = 0 := k _ _ (cov_spec f x)

end NR15.Radius
