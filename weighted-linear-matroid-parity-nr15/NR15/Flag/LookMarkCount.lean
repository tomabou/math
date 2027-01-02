import NR15.Flag.History

/-! Repeated partial openings. Previous physical changes are left in
place. The final inspection, if any, only sees the earlier changes. -/
set_option autoImplicit false
namespace NR15.Flag.Lookahead
open NR53 NR53.Snapshot Finset Tail
variable {p T f D i k j b : ℕ} {X J Y Z W E : Selection p}

def count (X Y Z : Selection p) := #(candidates X Y Z)

def Stable (X J Y : Selection p) := Disjoint (changed X J) (changed J Y)

def Grows (f T i k : ℕ) : Prop := i = 0 ∨ f^i * T < k

def select (T : ℕ) (X J Z : Selection p) :=
  if T < count X J Z then changed X J else ∅

theorem start (X Z : Selection p) : count X X Z = 0 := by
  simp [count,candidates,changed]

theorem stable_start (X Y : Selection p) : Stable X X Y := by simp [Stable,changed]

theorem within : count X Y Z ≤ distance X Y := by
  rw [← changed_card]
  exact card_le_card inter_subset_left

theorem within_size (x : X.card ≤ k) (y : Y.card ≤ j) :
    count X Y Z ≤ k+j :=
  within.trans ((distance_le X Y).trans (Nat.add_le_add x y))

theorem Grows.first (f T k : ℕ) : Grows f T 0 k := Or.inl rfl

theorem Grows.next (h : Grows f T i k) (more : f * max T k < j) :
    Grows f T (i+1) j := by
  refine Or.inr (lt_of_le_of_lt ?_ more)
  rw [pow_succ',Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rcases h with rfl|h
  · simp
  exact h.le.trans (le_max_right _ _)

theorem Grows.stop (h : Grows f T i k) (pos : 0 < T) (last : D ≤ i+1)
    (bound : j ≤ f^D) (scale : 1 ≤ f) : j ≤ f * max T k := by
  by_contra! m
  have b := (h.next m).resolve_left (Nat.succ_ne_zero _)
  exact b.not_ge (bound.trans ((Nat.pow_le_pow_right scale last).trans
    (Nat.le_mul_of_pos_right _ pos)))

theorem Grows.limit (h : Grows f T i k) (pos : 0 < T) (start : 0 < D)
    (bound : k ≤ f^D) (scale : 1 ≤ f) : i < D := by
  rcases h with rfl|h
  · exact start
  exact lt_of_not_ge fun u => h.not_ge (bound.trans ((Nat.pow_le_pow_right scale u).trans
    (Nat.le_mul_of_pos_right _ pos)))

theorem select_sub : select T X J Z ⊆ changed X J := by
  unfold select
  split
  · exact Subset.rfl
  exact empty_subset _

namespace Stable
variable (h : Stable X J Y)
include h

theorem unchanged {a : Fin p} (m : a ∈ changed X J) : a ∈ J ↔ a ∈ Y := by
  have e := disjoint_left.mp h m
  simp only [changed,mem_union,mem_sdiff] at e
  tauto

theorem split : changed X Y = changed X J ∪ changed J Y := by
  ext a
  have e (t : a ∈ changed X J) := h.unchanged t
  simp only [changed,mem_union,mem_sdiff] at e ⊢
  tauto

theorem previous : changed X J ⊆ changed X Y := by
  rw [h.split]
  exact subset_union_left

theorem recent : changed J Y ⊆ changed X Y := by
  rw [h.split]
  exact subset_union_right

theorem measured : distance X Y = distance X J + distance J Y := by
  rw [← changed_card,← changed_card,← changed_card,h.split,card_union_of_disjoint h]

theorem prior_le : distance X J ≤ distance X Y := by rw [h.measured];omega
theorem step_le : distance J Y ≤ distance X Y := by rw [h.measured];omega

theorem cumulative (Z : Selection p) :
    candidates X Y Z = candidates X J Z ∪ candidates J Y Z := by
  ext a
  simp only [candidates,h.split,mem_inter,mem_union]
  by_cases m : a ∈ changed X J
  · have q : a ∈ changed J Z ↔ a ∈ changed Y Z := by
      simp only [changed,mem_union,mem_sdiff,h.unchanged m]
    rw [q]
    tauto
  tauto

theorem total (Z : Selection p) : count X Y Z = count X J Z + count J Y Z := by
  unfold count
  rw [h.cumulative,card_union_of_disjoint]
  exact Disjoint.mono inter_subset_left inter_subset_left h

theorem count_le : count X J Z ≤ count X Y Z := by rw [h.total];omega

theorem same (e : E ⊆ changed X J) : J ∩ E = Y ∩ E := by
  ext a
  rw [mem_inter,mem_inter]
  exact ⟨fun u => ⟨(h.unchanged (e u.2)).mp u.1,u.2⟩,
    fun u => ⟨(h.unchanged (e u.2)).mpr u.1,u.2⟩⟩

theorem agree : J ∩ select T X J Z = Y ∩ select T X J Z := h.same select_sub

theorem selected : select T X J Z ⊆ changed X Y := select_sub.trans h.previous

theorem observed :
    distance Z (align Y Z (select T X J Z)) =
      if T < count X J Z then count X J Z else 0 := by
  rw [← visible J Y _ _ h.agree]
  unfold select
  split
  · exact (full_candidates X J Z).symm
  simp [align,distance]

theorem marked : distance Z (align Y Z (changed X J)) = count X J Z := by
  rw [←visible J Y _ _ (h.same Subset.rfl)]
  exact (full_candidates X J Z).symm

theorem guarded (stop : count X Y Z ≤ f * max T (count X J Z)) :
    count X Y Z ≤ f * max T (distance Z (align Y Z (select T X J Z))) := by
  rw [h.observed]
  split
  · exact stop
  next g =>
    rw [max_eq_left (le_of_not_gt g)] at stop
    rwa [max_eq_left (Nat.zero_le T)]

theorem debit (E Z : Selection p) :
    distance X J + distance J Y + distance Y (align Y Z E) + distance Z (align Y Z E) =
      distance X Z + 2 * count X Y Z := by
  rw [←h.measured]
  exact flips X Y Z E

theorem final (stop : count X Y Z ≤ f * max T (count X J Z)) :
    let E := select T X J Z
    let W := align Y Z E
    E ⊆ changed X Y ∧ J ∩ E = Y ∩ E ∧
    count X Y Z ≤ f * max T (distance Z W) ∧
    (distance Z W = 0 ∨ T < distance Z W) ∧
    distance X Y + distance Y W ≤ distance X Z + 2 * count X Y Z := by
  refine ⟨h.selected,h.agree,h.guarded stop,?_,?_⟩
  · rw [h.observed]
    split
    · exact Or.inr ‹_›
    exact Or.inl rfl
  exact (Nat.le_add_right _ _).trans (flips X Y Z _).le

end Stable

theorem stable_of_separate {A : Type*} (a : Fin p → A) (hidden : Set A)
    (past : ∀ i ∈ changed X J, a i ∉ hidden)
    (new : ∀ i ∈ changed J Y, a i ∈ hidden) :
    Stable X J Y := disjoint_left.mpr fun i m n => past i m (new i n)

theorem stable_of_unchanged (m : J ∩ changed X J = Y ∩ changed X J) :
    Stable X J Y := by
  apply disjoint_left.mpr
  intro i h
  have q : i ∈ J ↔ i ∈ Y := by
    have z := Finset.ext_iff.mp m i
    simpa only [mem_inter,and_iff_left h] using z
  simp only [changed,mem_union,mem_sdiff,q]
  tauto

/-- Bounds at the beginning of a trial after exactly `i` openings. -/
structure Prefix (f T U i : ℕ) (X J Z : Selection p) : Prop where
  grows : Grows f T i (count X J Z)
  moved : distance X J ≤ i*U

theorem Prefix.start (f T U : ℕ) (X Z : Selection p) : Prefix f T U 0 X X Z := by
  exact ⟨Grows.first _ _ _,by simp [distance]⟩

namespace Prefix
variable {U : ℕ} (p₀ : Prefix f T U i X J Z)
include p₀

theorem covered (s : Stable X J Y) (one : distance J Y ≤ U) :
    distance X Y ≤ (i+1)*U := by
  rw [s.measured,Nat.succ_mul]
  exact Nat.add_le_add p₀.moved one

theorem later (s : Stable X J Y) (one : distance J Y ≤ U)
    (more : f * max T (count X J Z) < count X Y Z) :
    Prefix f T U (i+1) X Y Z :=
  ⟨p₀.grows.next more,p₀.covered s one⟩

theorem finish (s : Stable X J Y) (one : distance J Y ≤ U)
    (pos : 0 < T) (last : i+1 = D) (bound : D*U ≤ f^D) (scale : 1 ≤ f) :
    count X Y Z ≤ f * max T (count X J Z) :=
  p₀.grows.stop pos last.ge (within.trans ((p₀.covered s one).trans (last.symm ▸ bound))) scale

theorem available (pos : 0 < T) (start : 0 < D)
    (bound : D*U ≤ f^D) (scale : 1 ≤ f) (run : i ≤ D) : i < D :=
  p₀.grows.limit pos start (within.trans (p₀.moved.trans
    ((Nat.mul_le_mul_right _ run).trans bound))) scale

end Prefix

end NR15.Flag.Lookahead
