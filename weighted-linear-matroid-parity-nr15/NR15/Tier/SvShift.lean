import NR15.Tier.SvSpur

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


theorem cPair_ext (h : ∀ r : P, cPair p r = cPair q r) : p = q := by
  apply coef_ext
  intro i
  have e := h (letter F (i.1,!i.2))
  simpa only [pair_coef,Bool.not_not] using e

theorem cov_natural (g : Spin B) (f : D →ₗ[F] F) (x : D) :
    cov f (B x) = adj g (cov (f.comp B.toLinearMap) x) := by
  apply cPair_ext
  intro p
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj g) p
  rw [cPair_adj,cov_spec,cov_spec,← pass g]
  rfl

theorem cov_first (x : D) : cov vac.toLinearMap x = (firstVec x,0) :=
  cPair_ext (fun q => (cov_spec _ _ _).trans (cPair_first _ _).symm)

theorem cov_gen (f : D →ₗ[F] F) (u : V) : (cov f (gen F u)).1 = f 1 • u := by
  funext i
  change coef (cov f (gen F u)) (i,true) = _
  rw [coef_cov]
  simp [letter,act,coord,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,mul_comm]

theorem adj_back (g : Spin B) (p : P) : adj g.reverse (adj g p) = p := by
  apply act_unique
  intro x
  obtain ⟨x,rfl⟩ := B.symm.surjective x
  rw [← pass g.reverse]
  apply B.injective
  rw [B.apply_symm_apply,pass g,B.apply_symm_apply]

theorem adj_back' (g : Spin B) (p : P) : adj g (adj g.reverse p) = p := by
  apply adj_inj g.reverse
  rw [adj_back]

def shift (g : Spin B) (M : Endo) : Endo :=
  (adj g).comp (M.comp (adj g.reverse))

theorem shift_adj (g : Spin B) (M : Endo) (p : P) :
    shift g M (adj g p) = adj g (M p) := by
  simp only [shift,LinearMap.comp_apply,adj_back]

theorem Guard.shift (h : Guard M x) (g : Spin B) : Guard (Radius.shift g M) (B x) :=
  h.transport g (shift_adj _ _)

theorem adj_flip (a : I) (p : P) : adj (flipped a) p = -exchangeAt a p := by
  apply act_unique
  intro x
  obtain ⟨y,rfl⟩ := (flip F a).surjective x
  rw [← pass (flipped a),← neg_one_smul F (exchangeAt _ _),act_smul,neg_one_smul,
    Spin.commute,neg_neg]

theorem adj_flip_twice (a : I) (p : P) : adj (flipped a) (adj (flipped a) p) = p := by
  apply act_unique
  intro x
  have r := congrArg (flip F a) ((flipped a).pass p x)
  rw [pass (flipped a) (adj (flipped a) p),flip_twice,flip_twice] at r
  exact r.symm

theorem adj_flip_arm (e : i.1 ≠ a) (p : P) : coef (adj (flipped a) p) i = -coef p i := by
  rw [adj_flip]
  obtain ⟨j,_|_⟩ := i <;>
    simp [coef,exchangeAt,coord,axis,show j ≠ a from e,Ne.symm (show j ≠ a from e)]

end NR15.Radius
