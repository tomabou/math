import NR15.Tier.SvScene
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

theorem Scene.merge (h : Scene S P₀ L) (u : Scene T P₁ J) (d : Disjoint L J) :
    Scene (products S T) (combine P₀ P₁) (L ∪ J) := by
  refine ⟨h.both u,h.joint.products u.joint,?_,?_,?_⟩
  · rintro _ ⟨x,a,y,b,rfl⟩
    exact ((h.sits _ a).more Set.subset_union_left).product
      ((u.sits _ b).more Set.subset_union_right)
  · rintro _ ⟨x,a,y,b,rfl⟩ z
    rw [← mul_assoc,h.center _ a,mul_assoc,u.center _ b,mul_assoc]
  rintro _ ⟨x,a,y,b,rfl⟩
  rw [proj_both d]
  apply Guard.plus
  · exact (proj_local _).multiply (h.safe _ a) (h.sits _ a) (u.sits _ b) d
  rw [u.center _ b]
  exact (proj_local _).multiply (u.safe _ b) (u.sits _ b) (h.sits _ a) d.symm

theorem products_comm (h : Scene S P₀ L) :
    products S T = products T S := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x,a,y,b,rfl⟩
    exact ⟨y,b,x,a,(h.center _ a _).symm⟩
  rintro ⟨y,b,x,a,rfl⟩
  exact ⟨x,a,y,b,h.center _ a _⟩

def Paired (Y : Set I) : Spin.Structure I → Prop
  | .void => True
  | .pair a b => (a ∈ Y ↔ b ∈ Y)
  | .merge α β => Paired Y α ∧ Paired Y β
  | .stretchBy _ α => Paired Y α

def Divides (Y L : Set I) := ¬(L ⊆ Y ∨ Disjoint L Y)

def radius (Y : Set I) : Spin.Structure I → ℤ
  | .void | .pair _ _ => 0
  | .merge α β => max (radius Y α) (radius Y β)
  | .stretchBy l α => if Divides Y α.zone then radius Y α + 2*l else 0

variable {Y : Set I}

theorem paired_cover (b : Built r₀ α π s t P₀ B) (h : Paired Y α)
    (m : a ∈ α.zone) : ∃ j ∈ α.zone, j ≠ a ∧ (j ∈ Y ↔ a ∈ Y) := by
  induction b with
  | void => exact False.elim m
  | @pair i j _ _ _ e =>
    change j ∈ Y ↔ i ∈ Y at h
    rcases m with rfl|k
    · exact ⟨i,Or.inr rfl,e,h.symm⟩
    change a = i at k
    exact k.symm ▸ ⟨j,Or.inl rfl,e.symm,h⟩
  | merge _ _ _ l r =>
    rcases m with m|m
    · obtain ⟨j,k,e⟩ := l h.1 m
      exact ⟨j,Or.inl k,e⟩
    obtain ⟨j,k,e⟩ := r h.2 m
    exact ⟨j,Or.inr k,e⟩
  | raise _ _ _ _ _ _ _ _ _ l => exact l h m
  | adjust _ _ _ l => exact l h m

theorem divide_axes (b : Built r₀ α π s t P₀ B) (h : Paired Y α)
    (m : Divides Y α.zone) :
    (∃ i ∈ α.zone ∩ Y, ∃ j ∈ α.zone ∩ Y, i ≠ j) ∧
    (∃ i ∈ α.zone \ Y, ∃ j ∈ α.zone \ Y, i ≠ j) := by
  constructor
  · obtain ⟨i,g,u⟩ := Set.not_disjoint_iff.mp (fun e => m (Or.inr e))
    obtain ⟨j,w,e,k⟩ := paired_cover b h g
    exact ⟨i,⟨g,u⟩,j,⟨w,k.mpr u⟩,e.symm⟩
  obtain ⟨i,g,u⟩ := Set.not_subset.mp (fun e => m (Or.inl e))
  obtain ⟨j,w,e,k⟩ := paired_cover b h g
  exact ⟨i,⟨g,u⟩,j,⟨w,mt k.mp u⟩,e.symm⟩

end NR15.Radius
