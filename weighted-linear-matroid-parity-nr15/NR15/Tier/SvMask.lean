import NR15.Tier.SvSlice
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

def proj (L : Set I) : Endo :=
  ∑ i : Dir I, if i.1 ∈ L then (takeAt i).smulRight (letter F i) else 0

theorem coef_proj (L : Set I) (p : P) (i : Dir I) :
    coef (proj L p) i = if i.1 ∈ L then coef p i else 0 := by
  change takeAt i _ = _
  rw [proj,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_eq_single i]
  · split <;> simp [takeAt,coef_smul,coef_letter]
  · intro j _ e
    split <;> simp [takeAt,coef_smul,coef_letter,e]
  simp

theorem proj_local (L : Set I) : Local (proj L : Endo) L := by
  constructor
  · intro p i h
    by_contra e
    exact h (by rw [coef_proj,ite_eq_right e])
  intro p q e
  apply coef_ext
  intro i
  rw [coef_proj,coef_proj]
  split
  · exact e i ‹_›
  rfl

theorem proj_proj (L : Set I) (p : P) : proj L (proj L p) = proj L p := by
  apply coef_ext
  intro i
  rw [coef_proj,coef_proj]; split <;> simp

theorem proj_empty : (proj ∅ : Endo) = 0 := by simp [proj]

theorem proj_both (e : Disjoint L J) : (proj (L∪J) : Endo) = proj L + proj J := by
  apply LinearMap.ext
  intro p
  apply coef_ext
  intro i
  rw [LinearMap.add_apply,coef_add,coef_proj,coef_proj,coef_proj]
  by_cases k : i.1 ∈ L
  · simp [k,Set.disjoint_left.mp e k]
  simp [k]

theorem degree_proj (s : I → ℤ) (L : Set I) : Degree s s (proj L : Endo) 0 (proj L) := by
  have r (i j) (k : i ≠ j) : slot (proj L : Endo) i j = 0 := by
    simp [slot,coef_proj,coef_letter,k.symm]
  constructor
  · intro i j h
    have e := not_ne_iff.mp (mt (r i j) h)
    simp [e]
  intro i j
  rcases eq_or_ne i j with rfl|h
  · simp
  simp [r _ _ h]

theorem shift_proj {g : Spin B} (u : Interior g L) :
    shift g (proj L) = proj L := by
  have r (p : P) : adj g (p - proj L p) = p - proj L p := by
    rw [expand (p-proj L p),map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul]
    by_cases h : i.1 ∈ L
    · have k : coef (p-proj L p) i = 0 := by
        change takeAt i _ = _
        rw [map_sub]
        exact sub_eq_zero.mpr ((coef_proj L p i).trans (ite_eq_left h)).symm
      simp [k]
    rw [u i h]
  apply LinearMap.ext
  intro p
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj g) p
  rw [shift_adj]
  have a := r q
  rw [map_sub] at a
  apply coef_ext
  intro i
  have k := congrArg (takeAt i) a
  rw [map_sub,map_sub] at k
  change coef (adj g q) i - coef (adj g (proj L q)) i = coef q i - coef (proj L q) i at k
  rw [coef_proj] at k ⊢
  by_cases e : i.1 ∈ L
  · rw [ite_eq_left e,sub_self] at k
    exact (sub_eq_zero.mp k).symm.trans (ite_eq_left e).symm
  rw [u.coords e,coef_proj,ite_eq_right e,ite_eq_right e]

end NR15.Radius
