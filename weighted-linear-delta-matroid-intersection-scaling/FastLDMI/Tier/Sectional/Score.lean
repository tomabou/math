import FastLDMI.Tier.Sectional.Vector

/-! # Score arithmetic on complementary sets of labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r : I → ℤ} {D E Z : Finset I} {c : ℤ}

omit [Fintype I] in
theorem within_subset (C : I → Prop) (D : Finset I) : within C D ⊆ D :=
  fun _ v => ((mem_within ..).mp v).1

omit [Fintype I] in
theorem within_scope (C : I → Prop) (D : Finset I) :
    ∀ i ∈ within C D, C i := fun _ v => ((mem_within ..).mp v).2

omit [Fintype I] in
theorem within_disjoint (C : I → Prop) (D E : Finset I) :
    Disjoint (within C D) (within (also C) E) := by
  rw [disjoint_left]
  exact fun _ a b => within_scope _ _ _ b (within_scope _ _ _ a)

omit [Fintype I] in
theorem within_union (C : I → Prop) (D : Finset I) :
    within C D ∪ within (also C) D = D := by
  ext
  simp only [mem_union,mem_within,also]
  tauto

omit [Fintype I] in
theorem within_fixed (t : ∀ i ∈ D, C i) : within C D = D := by
  ext i
  exact (mem_within ..).trans ⟨And.left,fun h => ⟨h,t i h⟩⟩

omit [Fintype I] in
theorem swapped_left (t : ∀ i ∈ D, C i) (E : Finset I) :
    within C (D ∪ within (also C) E) = D := by
  ext i
  simp only [mem_within,mem_union,also]
  exact ⟨fun h => h.1.resolve_right (fun g => g.2 h.2),
    fun u => ⟨Or.inl u,t i u⟩⟩

omit [Fintype I] in
theorem swapped_right (t : ∀ i ∈ D, C i) (E : Finset I) :
    within (also C) (D ∪ within (also C) E) = within (also C) E := by
  ext i
  simp only [mem_within,mem_union,also]
  exact ⟨fun h => h.1.resolve_left (fun g => h.2 (t i g)),fun u => ⟨Or.inr u,u.2⟩⟩

theorem split_cost (C : I → Prop) (q : I → ℤ) (D : Finset I) :
    cost q (within C D) + cost q (within (also C) D) = cost q D := by
  unfold cost
  rw [←sum_union (within_disjoint ..),within_union]

theorem swap_cost (t : ∀ i ∈ D, C i) (E : Finset I) (q : I → ℤ) :
    cost q (D ∪ within (also C) E) =
      cost q E + cost q D - cost q (within C E) := by
  have h := split_cost C q E
  have v := split_cost C q (D ∪ within (also C) E)
  rw [swapped_left t,swapped_right t] at v
  omega

theorem cost_congr (h : ∀ i, C i → q i = r i) (g : ∀ i ∈ D, C i) :
    cost q D = cost r D := sum_congr rfl fun i u => h i (g i u)

def extend (C : I → Prop) (q r : I → ℤ) : I → ℤ := by
  classical
  exact fun i => if C i then q i else r i

theorem extend_eq (u : C i) (q r : I → ℤ) : extend C q r i = q i := by
  classical
  exact if_pos u

theorem extend_ne (u : ¬ C i) (q r : I → ℤ) : extend C q r i = r i := by
  classical
  exact if_neg u

theorem extend_cost (C : I → Prop) (q r : I → ℤ) (D : Finset I) :
    cost (extend C q r) D =
      cost r D + cost q (within C D) - cost r (within C D) := by
  have a := split_cost C r D
  have b := split_cost C (extend C q r) D
  rw [cost_congr (fun _ x => extend_eq x _ _) (within_scope C D),
    cost_congr (fun _ x => extend_ne x _ _) (within_scope (also C) D)] at b
  rw [←a,←b]
  ring

theorem swap_le (q : I → ℤ) (h : ∀ i ∈ D, C i)
    (w : score q (D ∪ within (also C) E) ≤ score q E) :
    score q D ≤ score q (within C E) := by
  rw [score_eq,score_eq,swap_cost h] at w
  rw [score_eq,score_eq]
  omega

theorem extend_le (q r : I → ℤ) (h : ∀ i ∈ D, C i)
    (w : score (extend C q r) D ≤ score (extend C q r) (within C E)) :
    score q D ≤ score q (within C E) := by
  have t : ∀ i, C i → extend C q r i = q i := fun _ t => extend_eq t _ _
  rw [score_eq,score_eq,cost_congr t h,cost_congr t (within_scope C E)] at w
  rw [score_eq,score_eq]
  omega

end
end FastLDMI.Tier.Sectional
