import FastLDMI.HI.Rank

/-!
# Correctness of the label order

A newly activated endpoint follows every old label at its level.
A new tip is placed directly after its parent among the old labels.
Both choices are encoded by the ordinary stable rank passes.
-/
namespace FastLDMI.HI
open Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a c e f g i j r u v : V T I R} {X Y : Finset (V T I R)}
    {p : V T I R → V T I R}

omit [Fintype I] [Fintype R] in
theorem Forest.capped (h : Forest B d) (hi : i ∈ B.assigned) : B.level i ≤ d := by
  by_cases l : d+1 < 2 * B.level i
  · obtain ⟨j,_,_,_,k⟩ := h.high _ hi l
    omega
  omega

structure Layout (B C : Board T I R K) (d : ℕ) (X Y : Finset (V T I R))
    (c f : V T I R) (p : V T I R → V T I R) : Prop where
  old : Forest B d
  small : ∀ x, B.rank x < Fintype.card (V T I R)
  assigned : C.assigned = B.assigned ∪ X ∪ Y
  oldX : Disjoint B.assigned X
  oldY : Disjoint B.assigned Y
  sep : Disjoint X Y
  oldlevel : ∀ i ∈ B.assigned, C.level i = B.level i
  oldmask : ∀ i ∈ B.assigned, C.mask i = B.mask i
  max : ∀ i ∈ X, C.level i ≤ d
  high : ∀ i ∈ X, d ≤ 2 * C.level i
  tip : ∀ i ∈ Y, c ∈ B.assigned ∧ C.level i = B.level c
  ranks : C.rank = place B.rank C.level d C.assigned X Y c f p

namespace Layout
variable (h : Layout B C d X Y c f p)
include h

theorem assignedOld (hi : i ∈ B.assigned) : i ∈ C.assigned := by
  rw [h.assigned]
  exact mem_union_left _ (mem_union_left _ hi)

theorem assignedX (hi : i ∈ X) : i ∈ C.assigned := by
  rw [h.assigned]
  exact mem_union_left _ (mem_union_right _ hi)

theorem assignedY (hi : i ∈ Y) : i ∈ C.assigned := by
  rw [h.assigned]
  exact mem_union_right _ hi

theorem capped (hi : i ∈ C.assigned) : C.level i ≤ d := by
  rw [h.assigned] at hi
  rcases mem_union.mp hi with m|m
  · rcases mem_union.mp m with a|a
    · rw [h.oldlevel _ a]; exact h.old.capped a
    exact h.max _ a
  obtain ⟨a,b⟩ := h.tip _ m
  rw [b]; exact h.old.capped a

theorem inj : Function.Injective C.rank := by
  rw [h.ranks]; exact place_inj h.old.ranks

theorem small' (x : V T I R) : C.rank x < Fintype.card (V T I R) := by
  rw [h.ranks]; exact place_bound ..

theorem order (hi : i ∈ C.assigned) (hj : j ∈ C.assigned)
    (le : C.rank i ≤ C.rank j) : C.level i ≤ C.level j := by
  rw [h.ranks,place,pass.le_iff] at le
  simp only [bandKey,hi,hj,if_true] at le
  exact le.elim le_of_lt (fun e => e.1.le)

theorem later (hi : i ∈ C.assigned) (hj : j ∉ C.assigned) : C.rank i < C.rank j := by
  rw [h.ranks,place]; apply pass.by_key
  simp [bandKey,hi,hj,Nat.lt_succ_of_le (h.capped hi)]

theorem compare (hi : i ∈ C.assigned) (hj : j ∈ C.assigned) (le : C.level i ≤ C.level j)
    (lt : freshKey X i < freshKey X j ∨ freshKey X i = freshKey X j ∧
      (rowKey B.rank p X Y c i < rowKey B.rank p X Y c j ∨
        rowKey B.rank p X Y c i = rowKey B.rank p X Y c j ∧ tieKey Y f i < tieKey Y f j)) :
    C.rank i < C.rank j := by
  rw [h.ranks,place,pass.lt_iff]
  simp only [bandKey,hi,hj,if_true]
  rcases le.eq_or_lt with eq|lt'
  · refine .inr ⟨eq,pass.lt_iff.mpr ?_⟩
    exact lt.imp_right (fun z => ⟨z.1,pass.lt_iff.mpr (z.2.imp_right
      (fun p => ⟨p.1,pass.by_key _ p.2⟩))⟩)
  exact .inl lt'

theorem older (hi : i ∈ B.assigned) (hj : j ∈ B.assigned)
    (lt : B.rank i < B.rank j) : C.rank i < C.rank j := by
  apply h.compare (h.assignedOld hi) (h.assignedOld hj)
  · rw [h.oldlevel _ hi,h.oldlevel _ hj]
    exact h.old.order _ hi _ hj lt.le
  have a := disjoint_left.mp h.oldX hi
  have b := disjoint_left.mp h.oldX hj
  have l := disjoint_left.mp h.oldY hi
  have k := disjoint_left.mp h.oldY hj
  exact .inr ⟨by simp [freshKey,a,b],.inl (by simpa [rowKey,a,b,l,k])⟩

theorem ranked (hi : i ∈ B.assigned) (hj : j ∈ B.assigned) :
    C.rank i ≤ C.rank j ↔ B.rank i ≤ B.rank j := by
  constructor
  · exact fun l => le_of_not_gt (mt (h.older hj hi) l.not_gt)
  intro le
  rcases le.eq_or_lt with eq|lt
  · exact (congrArg C.rank (h.old.ranks eq)).le
  exact (h.older hi hj lt).le

theorem appended (hi : i ∈ B.assigned) (hj : j ∈ X)
    (le : C.level i ≤ C.level j) : C.rank i < C.rank j := by
  apply h.compare (h.assignedOld hi) (h.assignedX hj) le
  exact .inl (by simp [freshKey,disjoint_left.mp h.oldX hi,hj])

theorem next (hr : r ∈ Y) : C.rank c < C.rank r := by
  obtain ⟨hc,eq⟩ := h.tip _ hr
  apply h.compare (h.assignedOld hc) (h.assignedY hr) (by rw [eq,h.oldlevel _ hc])
  have a := disjoint_left.mp h.oldX hc
  have b := disjoint_right.mp h.sep hr
  have z := disjoint_left.mp h.oldY hc
  exact .inr ⟨by simp [freshKey,a,b],.inr ⟨by simp [rowKey,a,b,hr,z],
    by unfold tieKey; rw [if_neg z,if_pos hr]; split <;> decide⟩⟩

theorem inserted (hr : r ∈ Y) (hi : i ∈ B.assigned)
    (lt : B.rank c < B.rank i) : C.rank r < C.rank i := by
  obtain ⟨hc,eq⟩ := h.tip _ hr
  apply h.compare (h.assignedY hr) (h.assignedOld hi)
  · rw [eq,h.oldlevel _ hi]; exact h.old.order _ hc _ hi lt.le
  have a := disjoint_left.mp h.oldX hi
  have b := disjoint_right.mp h.sep hr
  have z := disjoint_left.mp h.oldY hi
  exact .inr ⟨by simp [freshKey,a,b],.inl (by simpa [rowKey,a,b,z,hr])⟩

theorem reversed (hi : i ∈ X) (hj : j ∈ X) (le : C.level i ≤ C.level j)
    (lt : B.rank (p j) < B.rank (p i)) : C.rank i < C.rank j := by
  apply h.compare (h.assignedX hi) (h.assignedX hj) le
  refine .inr ⟨by simp [freshKey,hi,hj],.inl ?_⟩
  simp only [rowKey,hi,hj,if_true]
  have := h.small (p i)
  omega

theorem first (hf : f ∈ X) (hj : j ∈ X) (ne : j ≠ f)
    (le : C.level f ≤ C.level j) (eq : p f = p j) : C.rank f < C.rank j := by
  apply h.compare (h.assignedX hf) (h.assignedX hj) le
  exact .inr ⟨by simp [freshKey,hf,hj],.inr ⟨by simp [rowKey,hf,hj,eq],
    by simp [tieKey,ne,disjoint_left.mp h.sep hf,disjoint_left.mp h.sep hj]⟩⟩

end Layout
end FastLDMI.HI
