import NR53.RecoverySides
import NR53.RecoveryArea

/-! The row parameter includes the heavy child and every light row even before a cuts witness has been installed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery
open Finset Contacts Substitute
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I]
  {S Y : H → Finset I} {M : Finset I} {x y : H} {m n N : ℕ} {δ : ℝ}

def rowMass (M : Finset I) (S Y : H → Finset I) (x : H) :=
  mass ((S x ∪ Y x) ∩ M)

theorem rowMass_le (M : Finset I) (S Y : H → Finset I) (x : H) :
    rowMass M S Y x ≤ mass M := Nat.succ_le_succ (card_le_card inter_subset_right)

theorem Cuts.rowMass_eq (c : Cuts S Y M) (x : H) :
    rowMass M S Y x = mass (rows M S x) := by
  rw [rowMass,union_eq_left.mpr (c.child x)]
  rfl

theorem inside_box (M : Finset I) (S Y : H → Finset I) (x : H) :
    Box (heavy M Y x).card (light M S Y x).card (fringe S Y x).card
      (rowMass M S Y x) (width I) := by
  refine ⟨mass_pos _,ambient _,?_,?_,(box M S Y x).rest⟩
  · have e : Y x ⊆ S x ∪ Y x := subset_union_right
    exact (card_le_card (inter_subset_inter_right e)).trans (Nat.le_succ _)
  exact Nat.succ_le_succ (card_le_card (inter_subset_inter_right
    (sdiff_subset.trans subset_union_left)))

/-! Sum the prices using any common row bound for the particular visited subtree. -/
theorem rate_increase (h : 0 < δ) (a : n ≤ m) (N : ℕ) :
    rate δ n N ≤ rate δ m N :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (WideChoice.unit_mono_both (by linarith) (Nat.mul_le_mul_left 8 a) le_rfl)
      (by positivity)) (by positivity)

theorem collect_rates (h : 0 < δ) (L : Finset H) (f : ℝ) (hf : 0 ≤ f)
    (p : 0 < m) (u : ∀ x ∈ L, rowMass M S Y x ≤ m)
    (q : (∑ x ∈ L, (area M S Y x:ℝ)) ≤ 16*((m:ℝ)*width I)*logFactor m) :
    ∑ x ∈ L, f * charge δ (heavy M Y x).card (light M S Y x).card (fringe S Y x).card
      (rowMass M S Y x) (width I) ≤ f * rate δ m (width I) * (16*((m:ℝ)*width I)*logFactor m) := by
  have r := zero_le_one.trans ((scale h p (width_pos I)).1.trans (scale h p (width_pos I)).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left q (mul_nonneg hf r))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [charge,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rate_increase h (u i hi) _) hf) (by positivity)

/-! Below a cut only row–axis pairs whose first coordinate belongs to the cut can be charged. -/
namespace Cuts
variable (c : Cuts S Y M)

include c

theorem local_area (z : H) :
    ∑ x ∈ below S z, (heavy M Y x).card * (fringe S Y x).card ≤
      (rows M S z).card * Fintype.card I := by
  let f := fun x => heavy M Y x ×ˢ fringe S Y x
  have u : (↑(below S z) : Set H).PairwiseDisjoint f := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro a e p
    obtain ⟨i,j⟩ := mem_product.mp e
    obtain ⟨k,l⟩ := mem_product.mp p
    exact ne (c.toTree.unique _ _ _ _ (c.at_first i j) (c.at_first k l))
  have v : (below S z).biUnion f ⊆ rows M S z ×ˢ (univ : Finset I) := by
    intro a ha
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp ha
    have t := mem_inter.mp (mem_product.mp h).1
    exact mem_product.mpr ⟨mem_inter.mpr ⟨mem_below.mp hx (c.child x t.1),t.2⟩,mem_univ _⟩
  have b := card_le_card v
  rw [card_biUnion u,card_product,card_univ] at b
  simpa only [f,card_product] using b

end Cuts

/-! Count a light row in its own local logarithmic range. Occurrences at a given tier are unique. -/
theorem Cuts.local_light (c : Cuts S Y M) (z : H) :
    ∑ x ∈ below S z, (light M S Y x).card ≤ (rows M S z).card*(logFactor (rows M S z).card + 1) := by
  have u : (↑(below S z) : Set H).PairwiseDisjoint (levels M S Y) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro a e v
    obtain ⟨i,h,rfl⟩ := mem_image.mp e
    obtain ⟨j,k,w⟩ := mem_image.mp v
    obtain ⟨rfl,l⟩ := Prod.mk.inj w
    exact ne (c.distinct h k l.symm)
  have v : (below S z).biUnion (levels M S Y) ⊆ rows M S z ×ˢ range (logFactor (rows M S z).card + 1) := by
    intro a ha
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp ha
    obtain ⟨i,e,rfl⟩ := mem_image.mp h
    have r : (rows M S x).card ≤ (rows M S z).card := card_le_card (inter_subset_inter_right (mem_below.mp hx))
    exact mem_product.mpr ⟨mem_inter.mpr
      ⟨mem_below.mp hx (mem_sdiff.mp (mem_inter.mp e).1).1,(mem_inter.mp e).2⟩,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (r.trans (Nat.le_add_right _ 2))))⟩
  have b := card_le_card v
  rw [card_biUnion u,card_product,card_range] at b
  have k (x : H) : (levels M S Y x).card = (light M S Y x).card :=
    card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1
  simpa only [k] using b

/-! The area needed for one cut subtree is controlled by its own row count. -/
theorem Cuts.below_area (z : H) (c : Cuts S Y M) (n : (below S z).card ≤ 12 * mass (rows M S z)) :
    ∑ x ∈ below S z, Recovery.area M S Y x ≤ 16 * (mass (rows M S z) * width I) * logFactor (mass (rows M S z)) := by
  have a := c.local_area z
  have l := c.local_light z
  have v : (rows M S z).card ≤ mass (rows M S z) := Nat.le_succ _
  have u := logFactor_mono v
  have r := logFactor_pos (mass (rows M S z))
  have q : ∑ x ∈ below S z, (light M S Y x).card ≤ mass (rows M S z) * (2*logFactor (mass (rows M S z))) :=
    l.trans (Nat.mul_le_mul v (by omega))
  have s : (below S z).card ≤ 12 * mass (rows M S z) * logFactor (mass (rows M S z)) :=
    n.trans (Nat.le_mul_of_pos_right _ r)
  have b : (rows M S z).card * Fintype.card I ≤ mass (rows M S z) * width I * logFactor (mass (rows M S z)) :=
    (Nat.mul_le_mul v (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ r)
  simp only [Recovery.area,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,mul_one]
  apply le_trans (add_le_add (a.trans b) (Nat.mul_le_mul_right _ (add_le_add q s)))
  nlinarith [Nat.zero_le (mass (rows M S z)*width I*logFactor (mass (rows M S z)))]

end NR53.Recovery
