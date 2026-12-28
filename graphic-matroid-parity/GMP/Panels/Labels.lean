import GMP.Panels.Transport

/-!
# Historical sizes and the cost of maintaining labels

All rows, including individually deleted rows, count toward the size of
a color. Charging a relabel to the logarithm of this size pays for every
merge. The total membership of classes still containing a pending row is
a second potential, covering disposal of an entire class.
-/

namespace GMP.Panels.Front

open UMP.Root Finset

variable {R : Type} [DecidableEq R] [Fintype R] (u v : Front R)

def fiber (c : R) := univ.filter (fun i => u.tint i = c)

@[simp] theorem mem_fiber {i c : R} : i ∈ u.fiber c ↔ u.tint i = c := by
  simp [fiber]

def width (i : R) := (u.fiber (u.tint i)).card

theorem width_pos (i : R) : 0 < u.width i :=
  card_pos.mpr ⟨i,by simp⟩

theorem width_le (i : R) : u.width i ≤ Fintype.card R := card_le_univ _

theorem width_mono (h : u.Refines v) (i : R) : u.width i ≤ v.width i := by
  apply card_le_card
  intro j
  simp only [mem_fiber]
  exact h.same j i

theorem width_merged {i j : R} (hne : u.tint i ≠ u.tint j) :
    (u.join i j).width j = u.width i + u.width j := by
  have sep : Disjoint (u.fiber (u.tint i)) (u.fiber (u.tint j)) := by
    rw [disjoint_left]
    exact fun _ hx hy => hne ((u.mem_fiber.mp hx).symm.trans (u.mem_fiber.mp hy))
  unfold width
  rw [← card_union_of_disjoint sep]
  congr 1
  ext x
  simp only [mem_union,mem_fiber,join,merge,ite_true]
  split <;> grind

def relabel := ∑ i, ((Fintype.card R).log2 - (u.width i).log2)

theorem relabel_le : u.relabel ≤ Fintype.card R * (Fintype.card R).log2 := by
  simpa [relabel] using (sum_le_sum (s := (univ : Finset R))
    (fun i _ => Nat.sub_le (Fintype.card R).log2 (u.width i).log2))

private theorem log_mono {m n : ℕ} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hn : n = 0
  · have hm : m = 0 := by omega
    rw [hn,hm]
  rw [Nat.le_log2 hn]
  by_cases hm : m = 0
  · simp [hm]
    omega
  exact (Nat.log2_self_le hm).trans h

theorem relabel_mono (h : u.Refines v) : v.relabel ≤ u.relabel := by
  apply sum_le_sum
  intro i _
  exact Nat.sub_le_sub_left (log_mono (width_mono _ _ h i)) _

theorem relabel_drop {i j : R} (hne : u.tint i ≠ u.tint j)
    (small : u.width j ≤ u.width i) :
    (u.join i j).relabel + u.width j ≤ u.relabel := by
  let w := u.join i j
  have double : 2 * u.width j ≤ w.width j := by
    rw [show w = u.join i j from rfl,u.width_merged hne]
    omega
  have rise := log_mono double
  rw [Nat.log2_two_mul (u.width_pos j).ne'] at rise
  have count : ∑ x, (if u.tint x = u.tint j then (1:ℕ) else 0) = u.width j := by
    rw [sum_boole]
    rfl
  unfold relabel
  rw [← count,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : u.tint x = u.tint j
  · have same : u.width x = u.width j := congrArg (fun c => (u.fiber c).card) h
    have same' : w.width x = w.width j :=
      congrArg (fun c => (w.fiber c).card) ((u.refines_join i j).same _ _ h)
    have bound := log_mono (w.width_le j)
    rw [ite_eq_left h,same,same']
    omega
  · rw [ite_eq_right h,add_zero]
    exact Nat.sub_le_sub_left (log_mono (width_mono _ _ (u.refines_join i j) x)) _

def represented := univ.filter (fun x => ∃ y, u.keep y = true ∧ u.tint x = u.tint y)

@[simp] theorem mem_represented {x : R} : x ∈ u.represented ↔
    ∃ y, u.keep y = true ∧ u.tint x = u.tint y := by
  simp [represented]

theorem represented_mono (same : v.tint = u.tint) (h : u.Refines v) :
    v.represented ⊆ u.represented := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := v.mem_represented.mp hx
  exact u.mem_represented.mpr ⟨y,h.kept _ hy,by rwa [same] at eq⟩

theorem represented_merge {i j : R} (hi : u.keep i = true) (hj : u.keep j = true) :
    (u.join i j).represented ⊆ u.represented := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := (u.join i j).mem_represented.mp hx
  rw [mem_represented]
  rcases Front.join_tint eq with eq | ⟨l,_⟩
  · exact ⟨_,hy,eq⟩
  · exact l.elim (fun e => ⟨i,hi,e⟩) (fun e => ⟨j,hj,e⟩)

/-- Remove a complete color by the index of any of its members. -/
def retire (i : R) : Front R :=
  ⟨fun x => if u.tint x = u.tint i then false else u.keep x,u.tint⟩

omit [Fintype R] in
theorem refines_retire (i : R) : u.Refines (u.retire i) := by
  refine ⟨?_,fun _ _ h => h⟩
  intro x hx
  simp [retire] at hx
  exact hx.2

omit [Fintype R] in
theorem retire_retire (i j : R) : (u.retire i).retire j = post u i j := by
  simp only [retire,post,clear,Option.some.injEq]
  congr 1
  ext x
  grind

theorem represented_retire {i : R} (hi : u.keep i = true) :
    (u.retire i).represented.card + u.width i ≤ u.represented.card := by
  have sep : Disjoint (u.retire i).represented (u.fiber (u.tint i)) := by
    rw [disjoint_left]
    intro x hx bad
    obtain ⟨y,hy,eq⟩ := (u.retire i).mem_represented.mp hx
    have ne : u.tint y ≠ u.tint i := fun e => by simp [retire,e] at hy
    exact ne (eq.symm.trans (u.mem_fiber.mp bad))
  unfold width
  rw [← card_union_of_disjoint sep]
  apply card_le_card
  exact union_subset (represented_mono _ _ rfl (u.refines_retire i))
    (fun _ hx => u.mem_represented.mpr ⟨i,hi,u.mem_fiber.mp hx⟩)

end GMP.Panels.Front
