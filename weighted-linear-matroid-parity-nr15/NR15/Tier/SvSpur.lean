import NR15.Tier.SvJoint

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


def Spur (M : Endo) (L : Set I) (S : Set D) :=
  ∃ a b : I, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧
    ∀ f : D →ₗ[F] F, (∀ x ∈ S, M (cov f x) = 0) →
      ∀ x ∈ S, (cov f x).1 a = 0 ∧ (cov f x).1 b = 0

theorem Local.add (m : Local M L) (n : Local N J) : Local (M+N) (L∪J) := by
  refine ⟨fun p => ((m.sits _).more Set.subset_union_left).add
    ((n.sits _).more Set.subset_union_right),?_⟩
  intro p q h
  rw [LinearMap.add_apply,LinearMap.add_apply,m.uses p q (fun _ e => h _ (Or.inl e)),
    n.uses p q (fun _ e => h _ (Or.inr e))]

theorem Local.zero : Local (0:Endo) L :=
  ⟨fun _ => Within.zero _,fun _ _ _ => rfl⟩

theorem Local.skip (m : Local M L) (h : Within J p) (e : Disjoint L J) : M p = 0 := by
  rw [← map_zero M]
  apply m.uses
  intro i t
  rw [coef_zero]
  exact not_ne_iff.mp (mt (h i) (Set.disjoint_left.mp e t))

theorem Local.left_zero (m : Local M L) (n : Local N J) (e : Disjoint L J)
    (u : (M+N) p = 0) : M p = 0 := by
  apply coef_ext
  intro i
  rw [coef_zero]
  by_cases h : i.1 ∈ L
  · have r := congrArg (fun v => coef v i) u
    have w := not_ne_iff.mp (mt (n.sits p i) (Set.disjoint_left.mp e h))
    simpa only [LinearMap.add_apply,coef_add,w,add_zero,coef_zero] using r
  exact not_ne_iff.mp (mt (m.sits p i) h)

theorem cov_mul (u : OnAxes L x) (v : OnAxes J y) (d : Disjoint L J)
    (f : D →ₗ[F] F) (a : i.1 ∈ L) :
    coef (cov f (x*y)) i = coef (cov (f.comp (LinearMap.mulRight F y)) x) i := by
  rw [coef_cov,coef_cov,Within.act (Within.letter (i:=(i.1,!i.2)) a) u v d]
  rfl

theorem Spur.merge (h : Spur M L S) (m : Local M L) (n : Local N J) (d : Disjoint L J)
    (u : ∀ x ∈ S, OnAxes L x) (v : ∀ y ∈ T, OnAxes J y) :
    Spur (M+N) (L∪J) (products S T) := by
  obtain ⟨a,b,aa,bb,e,g⟩ := h
  refine ⟨a,b,Or.inl aa,Or.inl bb,e,?_⟩
  rintro f z _ ⟨x,k,y,l,rfl⟩
  have t (x) (j : x ∈ S) : M (cov (f.comp (LinearMap.mulRight F y)) x) = 0 := by
    refine (m.uses _ (cov f (x*y)) (fun _ h => (cov_mul (u x j) (v y l) d f h).symm)).trans ?_
    exact m.left_zero n d (z _ ⟨x,j,y,l,rfl⟩)
  have q := g _ t _ k
  exact ⟨(cov_mul (u x k) (v y l) d f (i:=(a,true)) aa).trans q.1,
    (cov_mul (u x k) (v y l) d f (i:=(b,true)) bb).trans q.2⟩

end NR15.Radius
