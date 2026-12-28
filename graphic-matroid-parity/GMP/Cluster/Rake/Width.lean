import GMP.Cluster.Rake.Complete

/-!
# Width of the final hierarchy

The sum of widths over all nonroot nodes is the sum of the two
child widths over all internal nodes. Subtracting this sum from the
total leaves exactly the number of original edges.
-/

namespace GMP.Cluster.Rake

open Finset

variable {N H i j k : ℕ} {f : Shape} {p : Journal}

def limit (N : ℕ) := 2*N-1

theorem Complete.room (h : Complete N H f p) : N ≤ limit N := h.catalog.fits

theorem Complete.top (h : Complete N H f p) : Valid (limit N) (limit N) :=
  ⟨h.nonempty.trans_le h.room,le_rfl⟩

theorem Complete.internal (h : Complete N H f p) (mem : i ∈ Ioc N (limit N)) :
    Valid (limit N) i ∧ Fork i p := by
  obtain ⟨a,b⟩ := mem_Ioc.mp mem
  exact ⟨⟨(Nat.zero_le _).trans_lt a,b⟩,h.catalog.fork _ a b⟩

theorem Fork.left_ok (q : Fork i p) (hi : Valid k i) : Valid k (p i).left :=
  ⟨q.left.1,q.left.2.le.trans hi.2⟩

theorem Fork.right_ok (q : Fork i p) (hi : Valid k i) : Valid k (p i).right :=
  ⟨q.right.1,q.right.2.le.trans hi.2⟩

theorem Complete.father (h : Complete N H f p) (lo : 1 ≤ i) (hi : i < limit N) :
    ∃ j, i < j ∧ j ∈ Ioc N (limit N) ∧ (p j).owns i := by
  obtain ⟨j,hj,own⟩ := h.parent i lo hi
  have gt : N < j := by
    by_contra! low
    have leaf := h.catalog.leaf _ ⟨hj.1,low⟩
    exact own.elim (fun l => (Nat.ne_of_gt lo) (l.symm.trans leaf.left))
      (fun r => (Nat.ne_of_gt lo) (r.symm.trans leaf.right))
  exact ⟨j,h.catalog.before hj lo own,mem_Ioc.mpr ⟨gt,hj.2⟩,own⟩

theorem Complete.decompose (h : Complete N H f p) (w : ℕ → ℕ) :
    (∑ j ∈ Ico 1 (limit N), w j) =
      ∑ i ∈ Ioc N (limit N), (w (p i).left + w (p i).right) := by
  let S := Ioc N (limit N)
  let L := fun i => (p i).left
  let R := fun i => (p i).right
  have injL : Set.InjOn L S := by
    intro i hi j hj eq
    exact h.catalog.unique i (h.internal hi).1 j (h.internal hj).1 _
      (h.internal hi).2.left.1 (.inl rfl) (.inl eq.symm)
  have injR : Set.InjOn R S := by
    intro i hi j hj eq
    exact h.catalog.unique i (h.internal hi).1 j (h.internal hj).1 _
      (h.internal hi).2.right.1 (.inr rfl) (.inr eq.symm)
  have distinct : Disjoint (S.image L) (S.image R) := by
    rw [disjoint_left]
    intro x a b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    obtain ⟨j,hj,eq⟩ := mem_image.mp b
    have id := h.catalog.unique i (h.internal hi).1 j (h.internal hj).1 _
      (h.internal hi).2.left.1 (.inl rfl) (.inr eq)
    subst j
    exact (h.internal hi).2.distinct eq.symm
  have parts : Ico 1 (limit N) = S.image L ∪ S.image R := by
    ext x
    rw [mem_Ico,mem_union]
    constructor
    · rintro ⟨lo,hi⟩
      obtain ⟨j,_,mem,left|right⟩ := h.father lo hi
      · exact .inl (mem_image.mpr ⟨j,mem,left⟩)
      exact .inr (mem_image.mpr ⟨j,mem,right⟩)
    rintro (hit|hit)
    · obtain ⟨i,mem,rfl⟩ := mem_image.mp hit
      obtain ⟨hi,q⟩ := h.internal mem
      exact ⟨q.left.1,q.left.2.trans_le hi.2⟩
    obtain ⟨i,mem,rfl⟩ := mem_image.mp hit
    obtain ⟨hi,q⟩ := h.internal mem
    exact ⟨q.right.1,q.right.2.trans_le hi.2⟩
  rw [parts,sum_union distinct,sum_image injL,sum_image injR,sum_add_distrib]

theorem Complete.width (h : Complete N H f p) : (p (limit N)).size = N := by
  let w := fun i => (p i).size
  have inc : Icc 1 (limit N) = insert (limit N) (Ico 1 (limit N)) := by
    ext i
    simp only [mem_insert,mem_Icc,mem_Ico]
    have := h.top.1
    omega
  have split : Icc 1 (limit N) = Icc 1 N ∪ Ioc N (limit N) := by
    ext i
    simp only [mem_Icc,mem_Ioc,mem_union]
    have := h.room
    omega
  have sep : Disjoint (Icc 1 N) (Ioc N (limit N)) := by
    rw [disjoint_left]
    intro i hi hit
    exact (mem_Ioc.mp hit).1.not_ge (mem_Icc.mp hi).2
  have leaves : ∑ i ∈ Icc 1 N, w i = N := by
    have fold : ∑ i ∈ Icc 1 N, w i = ∑ _i ∈ Icc 1 N, 1 := by
      exact sum_congr rfl (fun i hi => (h.catalog.leaf i (mem_Icc.mp hi)).size)
    rw [fold]
    simp
  have forks : ∑ i ∈ Ioc N (limit N), w i = ∑ j ∈ Ico 1 (limit N), w j := by
    rw [h.decompose w]
    exact sum_congr rfl (fun i hi => (h.internal hi).2.size)
  have total := congrArg (fun s : Finset ℕ => ∑ i ∈ s, w i) (inc.symm.trans split)
  rw [sum_insert (by simp),sum_union sep,leaves,forks] at total
  exact Nat.add_right_cancel total

end GMP.Cluster.Rake
