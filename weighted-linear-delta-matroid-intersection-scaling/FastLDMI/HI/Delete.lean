import FastLDMI.HI.Remnant

/-!
# Descending sweep of the reserve

The input axis is already ordered by insertion time, so a right
fold suffices. A separate once-computed mask indicates which pairs
are split, and hence retained.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] {F : Frozen T I R K} {l : List R} {j : R} {time : R → ℕ}

structure Tail (time : R → ℕ) (l : List R) : Prop where
  sorted : l.Pairwise fun i j => time i < time j
  suffix : ∀ i ∉ l, ∀ j ∈ l, time i < time j

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] in
theorem Tail.next (t : Tail time (j::l)) : Tail time l := by
  obtain ⟨h,k⟩ := List.pairwise_cons.mp t.sorted
  refine ⟨k,fun i n u m => ?_⟩
  by_cases e : i = j
  · exact e.symm ▸ h u m
  exact t.suffix _ (by simp [e,n]) _ (List.mem_cons_of_mem _ m)

omit [DecidableEq T] [DecidableEq I] [Field K] in
theorem tail_axis (axis : Axis R) : Tail (orderOf axis) axis.indices := by
  refine ⟨List.pairwise_iff_getElem.mpr ?_,fun i n => False.elim (n (axis.contains i))⟩
  intro i j hi hj lt
  rw [orderOf,orderOf,axis.nodup.idxOf_getElem _ hi,axis.nodup.idxOf_getElem _ hj]
  exact lt

def Frozen.pending (F : Frozen T I R K) (l : List R) : Finset R :=
  F.used.filter (fun i => i ∈ F.keep ∨ i ∉ l)

def Frozen.delete (F : Frozen T I R K) (k : Finset R) (l : List R) : Mat (V T I R) K :=
  l.foldr (fun j A =>
    if j ∈ F.used ∧ j ∉ k then strip A (bud j) (tip j) else A) F.A

variable [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K} {d : ℕ}

namespace Prepared
variable (p : Prepared F M d time)
include p

theorem delete (t : Tail time l) :
    Remnant F M time (F.delete F.keep l) (F.pending l) := by
  induction l with
  | nil =>
    have eq : F.pending [] = F.used := by simp [Frozen.pending]
    rw [eq]
    exact p.remnant
  | cons j l ih =>
    have h := ih t.next
    rw [Frozen.delete,List.foldr_cons]
    split
    · rename_i use
      obtain ⟨m,n⟩ := use
      have prior := (List.pairwise_cons.mp t.sorted).1
      have fresh : j ∉ l := fun h => lt_irrefl _ (prior j h)
      have active : j ∈ F.pending l := mem_filter.mpr ⟨m,.inr fresh⟩
      have sub : F.pending (j::l) = (F.pending l).erase j := by
        ext i
        simp only [Frozen.pending,mem_filter,mem_erase,List.mem_cons]
        grind
      rw [sub]
      apply h.peel active p n
      intro i hi free
      rw [← sub] at hi
      exact t.suffix i ((mem_filter.mp hi).2.resolve_left free) _ List.mem_cons_self
    rename_i skip
    have eq : F.pending (j::l) = F.pending l := by
      ext i
      simp only [Frozen.pending,mem_filter,List.mem_cons]
      grind
    rw [eq]
    exact h

theorem done (axis : Axis R) (clock : time = orderOf axis) :
    Remnant F M time (F.delete F.keep axis.indices) F.keep := by
  have e : F.pending axis.indices = F.keep := by
    ext i
    simp only [Frozen.pending,mem_filter,axis.contains,not_true_eq_false,or_false]
    exact and_iff_right_of_imp fun h => (Frozen.keep_iff.mp h).1
  exact e ▸ p.delete (clock.symm ▸ tail_axis axis)

end Prepared
end FastLDMI.HI
