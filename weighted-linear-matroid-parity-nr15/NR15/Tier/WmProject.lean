import NR15.Tier.WfSlice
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

variable {Y : Set I} {g : Spin B} {g' : Spin E}

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}


theorem Slice.keep (a : Slice g L) :
    shift g (proj L) = proj L := by
  apply LinearMap.ext
  intro p
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj g) p
  rw [shift_adj]
  apply coef_ext
  intro i
  rw [coef_proj,expand_apply,expand_apply]
  by_cases v : i.1 ∈ L
  · rw [ite_eq_left v]
    apply sum_congr rfl
    intro j _
    by_cases e : slot (adj g) i j = 0
    · rw [slot] at e; simp only [e,mul_zero]
    rw [coef_proj,ite_eq_left ((a _ _ e).mp v)]
  rw [ite_eq_right v]
  apply sum_eq_zero
  intro j _
  by_cases e : slot (adj g) i j = 0
  · rw [slot] at e; simp only [e,mul_zero]
  rw [coef_proj,ite_eq_right (mt (a _ _ e).mpr v),zero_mul]

theorem change_inside (z : ∀ x, R x = Wᵀ *ᵥ x)
    (b : ∀ x, R.symm x = (W⁻¹)ᵀ *ᵥ x)
    (u : ∀ i j, W i j ≠ 0 → (i ∈ L ↔ j ∈ L))
    (v : ∀ i j, W⁻¹ i j ≠ 0 → (i ∈ L ↔ j ∈ L)) :
    Slice (changed R) L := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ m <;>
    simp only [slot,coef,letter,adj_change,Bool.false_eq_true,ite_false,ite_true,
      map_zero,Pi.zero_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearMap.zero_apply,ne_eq,not_true_eq_false] at m ⊢
  · change (R.symm (axis F i)) j ≠ 0 at m
    rw [b,Matrix.mulVec,dot_axis] at m
    exact v i j m
  rw [z,Matrix.mulVec,dot_axis] at m
  exact (u j i m).symm

theorem Stamp.intro_slice (h : Stamp Y Set.univ g s S d N)
    (v : Slice g' Y) :
    Stamp Y Set.univ (g'.chain g) s S d N := by
  have p : shift (g'.chain g) (proj (Set.univ ∩ Y)) = shift g (proj (Set.univ ∩ Y)) := by
    rw [Set.univ_inter,shift_chain g' g,v.keep]
  refine ⟨fun i e => (e trivial).elim,h.nonneg,?_,h.loc,h.guarded,?_,h.wet⟩
  · rw [p];exact h.degree
  rw [p];exact h.dry

end NR15.Radius
