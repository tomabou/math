import NR15.Tier.SvShift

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


def Spread (L : Set I) (S : Set D) :=
  ∀ a ∈ L, axis F a ∈ Submodule.span F (firstVec '' S)

theorem Spread.ann {U : Type} [AddCommMonoid U] [Module F U]
    (d : Spread L S) (f : V →ₗ[F] U) (m : ∀ x ∈ S, f (firstVec x) = 0)
    (a : I) (k : a ∈ L) : f (axis F a) = 0 := by
  have r : Submodule.span F (firstVec '' S) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨x,h,rfl⟩;exact m x h)
  exact r (d a k)

def enter (F I : Type) [Field F] : (I → F) →ₗ[F] ((I → F) × Dual F (I → F)) :=
  LinearMap.inl _ _ _

def capture (a : I) : D →ₗ[F] D :=
  (flip F a).toLinearMap.comp (focus a)

theorem capture_eq (a : I) (x : D) : capture a x = gen F (firstVec (flip F a x)) :=
  focus_flip a x

theorem spreads (m : a ∈ L) (e : Submodule.span F S = Submodule.span F (stars F a L)) :
    Spread L ((flip F a) '' S) := by
  intro b t
  let r := firstVec.comp (flip F a).toLinearMap
  have w : firstVec '' ((flip F a) '' S) = r '' S := by rw [Set.image_image];rfl
  rw [w,← Submodule.map_span,e,Submodule.map_span]
  by_cases h : b = a
  · subst b
    exact Submodule.subset_span ⟨1,Or.inl rfl,star_vac _⟩
  have l : -(axis F b) ∈ Submodule.span F (r '' stars F a L) :=
    Submodule.subset_span ⟨_,Or.inr ⟨b,t,h,rfl⟩,star_arm h⟩
  simpa using Submodule.neg_mem _ l

theorem lower_hit (g : Local M L) (w : lower M ≠ 0) :
    ∃ a ∈ L, lower M (enter F I (axis F a)) ≠ 0 := by
  by_contra! e
  have t : (lower M).comp (enter F I) = 0 := by
    apply (Pi.basisFun F I).ext
    intro i
    rw [Pi.basisFun_apply,LinearMap.comp_apply]
    by_cases h : i ∈ L
    · exact e _ h
    have q := g.skip (Within.letter (F:=F) (i:=(i,true)) (Set.mem_singleton i))
      (Set.disjoint_singleton_right.mpr h)
    change M (axis F i,0) = 0 at q
    change (0,(M (axis F i,0)).2) = (0:P)
    rw [q];rfl
  apply w
  apply LinearMap.ext
  intro p
  exact DFunLike.congr_fun t p.1

end NR15.Radius
