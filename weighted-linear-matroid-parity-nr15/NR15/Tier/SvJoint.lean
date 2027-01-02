import NR15.Tier.SvRay

/-! Two proper subspaces cannot cover the choices. The result applies
to multilinear products in the original field, including finite fields. -/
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

def Joint (S : Set D) :=
  ∀ A B : Submodule F D, (∀ x ∈ S, x ∈ A ∨ x ∈ B) →
    (∀ x ∈ S, x ∈ A) ∨ (∀ x ∈ S, x ∈ B)

theorem Joint.space (U : Submodule F D) : Joint (U : Set D) := by
  intro A B k
  by_contra! e
  obtain ⟨⟨x,h,g⟩,⟨y,l,j⟩⟩ := e
  have t := (k x h).resolve_left g
  have v := (k y l).resolve_right j
  rcases k (x+y) (U.add_mem h l) with a | a
  · exact g (by simpa using A.sub_mem a v)
  exact j (by simpa using B.sub_mem a t)

theorem Joint.image (u : Joint S) (g : D →ₗ[F] D) : Joint (g '' S) := by
  intro A B k
  rcases u (A.comap g) (B.comap g) (fun x h => k _ ⟨x,h,rfl⟩) with e | e
  · exact Or.inl (by rintro _ ⟨x,h,rfl⟩;exact e _ h)
  exact Or.inr (by rintro _ ⟨x,h,rfl⟩;exact e _ h)

def products (S T : Set D) := {z | ∃ x ∈ S, ∃ y ∈ T, z = x*y}

def uniform (T : Set D) (U : Submodule F D) : Submodule F D where
  carrier := {x | ∀ y ∈ T, x*y ∈ U}
  zero_mem' := by intro y _;rw [zero_mul];exact U.zero_mem
  add_mem' := by
    intro x y u v t l
    rw [add_mul]
    exact U.add_mem (u t l) (v t l)
  smul_mem' := by
    intro c x u t l
    rw [smul_mul_assoc]
    exact U.smul_mem _ (u t l)

theorem Joint.products (s : Joint S) (t : Joint T) : Joint (Radius.products S T) := by
  intro A B h
  have d (x) (e : x ∈ S) : x ∈ uniform T A ∨ x ∈ uniform T B :=
    t (A.comap (LinearMap.mulLeft F x)) (B.comap (LinearMap.mulLeft F x))
      (fun y l => h _ ⟨x,e,y,l,rfl⟩)
  rcases s _ _ d with u | u
  · exact Or.inl (by rintro _ ⟨x,g,y,e,rfl⟩;exact u x g y e)
  exact Or.inr (by rintro _ ⟨x,g,y,e,rfl⟩;exact u x g y e)

end NR15.Radius
