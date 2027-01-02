import NR15.Tier.SvGuard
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

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

structure Scene (S : Set D) (P₀ : FamilyOut F I) (L : Set I) : Prop where
  span : Submodule.span F S = generatedBy P₀
  joint : Joint S
  sits : ∀ x ∈ S, OnAxes L x
  center : ∀ x ∈ S, ∀ y, y*x = x*y
  safe : ∀ x ∈ S, Guard (proj L) x

theorem Scene.star (u : Joint S) (aL : a ∈ L)
    (g : Submodule.span F S = generatedBy P₀)
    (m : generatedBy P₀ = Submodule.span F (stars F a L)) : Scene S P₀ L := by
  have w (x) (h : x ∈ S) : x ∈ Submodule.span F (stars F a L) := by
    rw [← m,← g];exact Submodule.subset_span h
  refine ⟨g,u,fun _ h => OnAxes.in_span (w _ h) (fun _ t => on_star aL t),
    ?_,fun _ h => mask_star aL (w _ h)⟩
  intro x h y
  have t := w x h
  clear h
  induction t using Submodule.span_induction with
  | mem x h => exact star_central h y
  | zero => rw [zero_mul,mul_zero]
  | add _ _ _ _ h k => rw [add_mul,mul_add,h,k]
  | smul _ _ _ h => rw [smul_mul_assoc,mul_smul_comm,h]

theorem Scene.void : Scene (generatedBy (neutral F I) : Set D) (neutral F I) ∅ := by
  refine ⟨Submodule.span_eq _,Joint.space _,?_,?_,?_⟩
  · exact fun _ h => (Built.good (π:=fun _ => 0) (p:=fun _ => 0) (s:=fun _ => 1)
      (r:=false) Built.void).stays h
  · exact fun _ h => (Built.good (π:=fun _ => 0) (p:=fun _ => 0) (s:=fun _ => 1)
      (r:=false) Built.void).central (fun _ => rfl) h
  intro x _
  rw [proj_empty]
  exact Guard.zero _

theorem Scene.pair (s t : I → ℤ) (a b : I) :
    Scene (generatedBy (leaf F s t a {a,b}) : Set D) (leaf F s t a {a,b}) {a,b} :=
  Scene.star (a:=a) (Joint.space _) (by simp) (Submodule.span_eq _) (by rw [generatedBy,leaf_set])

theorem Scene.peak (u : Scene S P₀ L) (aL : a ∈ L)
    (m : Realizes (stretch s a l) t (installed P₀ s A a v) (stars F a L)) :
    Scene ((Spin.peak s A a v) '' S) (installed P₀ s A a v) L := by
  apply Scene.star (u.joint.image _) aL _ m.span
  rw [← Submodule.map_span,u.span,generatedBy,generatedBy,installed,transfer_set,Submodule.map_span]

theorem mem_product (u : x ∈ Submodule.span F S) (v : y ∈ Submodule.span F T) :
    x*y ∈ Submodule.span F (products S T) := by
  induction u using Submodule.span_induction with
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [add_mul];exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ h
  | mem x e =>
    induction v using Submodule.span_induction with
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h g => rw [mul_add];exact Submodule.add_mem _ h g
    | smul c _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h
    | mem y f => exact Submodule.subset_span ⟨x,e,y,f,rfl⟩

theorem Scene.both (h : Scene S P₀ L) (u : Scene T P₁ J) :
    Submodule.span F (products S T) = generatedBy (combine P₀ P₁) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,g,y,k,rfl⟩
    exact in_product (by rw [← h.span];exact Submodule.subset_span g)
      (by rw [← u.span];exact Submodule.subset_span k)
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,g,k,_,_,_,rfl⟩
  exact mem_product (by rw [h.span];exact Submodule.subset_span ⟨_,_,_,g⟩)
    (by rw [u.span];exact Submodule.subset_span ⟨_,_,_,k⟩)

end NR15.Radius
