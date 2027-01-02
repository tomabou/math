import NR15.Tier.SvSpread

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


theorem flip_cov (x : D) (f : D →ₗ[F] F) (a : I) :
    (adj (flipped a) (cov f (focus a x))).1 =
      f (flip F a 1) • firstVec (flip F a x) := by
  have z : focus a x = flip F a (gen F (firstVec (flip F a x))) :=
    by rw [← focus_flip,flip_twice]
  rw [z,cov_natural (flipped a),adj_flip_twice,cov_gen]
  rfl

def tip (a : I) (M : Endo) := shift (flipped a) (lower M)

theorem tip_clear (a : I) (h : tip a M p = 0) :
    lower M (adj (flipped a) p) = 0 := by
  apply adj_inj (flipped a)
  rw [map_zero,← shift_adj,adj_flip_twice]
  exact h

theorem tip_hit (w : lower M ≠ 0) (a : I) : tip a M ≠ 0 := by
  intro h
  apply w
  apply LinearMap.ext;intro p
  have q := tip_clear (M:=M) (p:=adj (flipped a) p) a (by rw [h];rfl)
  rw [adj_flip_twice] at q
  exact q

theorem tip_acts (a : I) (x : D) (f : D →ₗ[F] F) :
    lower M (adj (flipped a) (cov f (focus a x))) =
      f (flip F a 1) • (lower M) (enter F I (firstVec (flip F a x))) := by
  rw [← map_smul]
  change (0,(M (_,0)).2) = (0,(M ((f _ • enter F I _).1,0)).2)
  rw [flip_cov]
  rfl

theorem spur_tip (s : Spread L ((flip F a) '' S)) (g : Local M L) (w : lower M ≠ 0)
    (u : b ∈ L) (v : c ∈ L) (m : b ≠ c) (r : b ≠ a) (t : c ≠ a) :
    Spur (tip a M) L ((focus a) '' S) := by
  refine ⟨b,c,u,v,m,?_⟩
  intro f e
  have l : f (flip F a 1) = 0 := by
    by_contra z
    obtain ⟨i,j,k⟩ := lower_hit g w
    apply k
    apply s.ann ((lower M).comp (enter F I)) _ _ j
    rintro _ ⟨x,h,rfl⟩
    have p := tip_clear _ (e _ ⟨x,h,rfl⟩)
    rw [tip_acts] at p
    exact (smul_eq_zero.mp p).resolve_left z
  rintro _ ⟨x,h,rfl⟩
  have q (i) (d : i ≠ a) : (cov f (focus a x)).1 i = 0 := by
    have z := adj_flip_arm (i:=(i,true)) d (cov f (focus a x))
    rw [coef_up,flip_cov,l,zero_smul,coef_up,Pi.zero_apply,eq_neg_iff_add_eq_zero,zero_add] at z
    exact z
  exact ⟨q b r,q c t⟩

end NR15.Radius
