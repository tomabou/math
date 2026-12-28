import GMP.Reduction.Array.Vertices

/-!
# Consecutive IDs and inverse IDs in one conditional scan

The first component of the state is the next ID. The two arrays hold
the original name of each assigned ID and the ID of each marked name.
Both arrays have the uncompressed capacity and are charged in full.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost Finset

abbrev Numbers := ℕ × Cells

def addID (i : ℕ) (s : Numbers) : Run Numbers :=
  Cost.bind (Cost.add s.1 1) fun k =>
  Cost.bind (Cost.write s.2.1 s.1 i) fun ids =>
  Cost.bind (Cost.write s.2.2 i s.1) fun rank =>
  ret (k,ids,rank)

def assign (bits : Array ℕ) (i : ℕ) (s : Numbers) : Run Numbers :=
  branch (isMarked bits i) (fun _ => addID i s) (fun _ => ret s)

def number (bits : Array ℕ) :=
  Cost.bind (size bits) fun n =>
  Cost.bind (alloc n 0) fun ids =>
  Cost.bind (alloc n 0) fun rank =>
  loop n (assign bits) (0,ids,rank)

variable {n : ℕ} {s : Numbers} {xs : List (Fin n)} {S : Finset (Fin n)}

/-- Only the occupied prefix is read in the forward table. -/
structure Numbered (xs : List (Fin n)) (s : Numbers) : Prop where
  count : s.1 = xs.length
  space : s.2.1.size = n
  width : s.2.2.size = n
  original : ∀ i (hi : i < xs.length), load s.2.1 i = xs[i].val
  rank : ∀ i (hi : i < xs.length), load s.2.2 xs[i].val = i

theorem Numbered.more (h : Numbered xs s) {p : Fin n}
    (fresh : p ∉ xs) (room : xs.length < n) :
    Numbered (xs ++ [p]) (addID p.val s).1 := by
  have name : p.val < s.2.2.size := p.isLt.trans_eq h.width.symm
  simp only [addID,Cost.bind,Cost.write,Cost.add,ret,h.count]
  refine ⟨by simp,Array.size_setIfInBounds.trans h.space,
    Array.size_setIfInBounds.trans h.width,?_,?_⟩
  · intro i hi
    rw [load_write _ _ _ _ (by rw [h.space]; exact room)]
    by_cases small : i < xs.length
    · rw [ite_eq_right (by omega),List.getElem_append_left small]
      exact h.original _ small
    · simp only [List.length_append,List.length_singleton] at hi
      have eq : i = xs.length := by omega
      subst i
      rw [ite_eq_left rfl,List.getElem_append_right le_rfl]
      simp
  · intro i hi
    rw [load_write _ _ _ _ name]
    by_cases small : i < xs.length
    · have ne : p.val ≠ xs[i].val := fun e =>
        fresh ((show p = xs[i] from Fin.ext e).symm ▸ List.getElem_mem _)
      rw [List.getElem_append_left small,ite_eq_right ne]
      exact h.rank _ small
    · simp only [List.length_append,List.length_singleton] at hi
      have eq : i = xs.length := by omega
      subst i
      rw [List.getElem_append_right le_rfl]
      simp

def names (bits : Array ℕ) (n i : ℕ) :=
  ((List.finRange n).take i).filter fun p => (isMarked bits p.val).1

theorem names_step (bits : Array ℕ) {i : ℕ} (hi : i < n) :
    names bits n (i+1) = if (isMarked bits i).1 then
      names bits n i ++ [⟨i,hi⟩] else names bits n i := by
  unfold names
  rw [List.take_succ_eq_append_getElem (by simpa using hi),List.filter_append]
  simp only [List.getElem_finRange,Fin.val_cast,List.filter_cons,List.filter_nil]
  split <;> simp

theorem names_le (bits : Array ℕ) (n i : ℕ) : (names bits n i).length ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem names_order (bits : Array ℕ) (n i : ℕ) :
    (names bits n i).Pairwise (· < ·) :=
  ((List.pairwise_lt_finRange n).sublist (List.take_sublist _ _)).filter _

theorem names_eq {bits : Array ℕ} (h : Represents S bits) :
    names bits n n = S.sort (· ≤ ·) := by
  apply (names_order _ _ _).eq_of_mem_iff S.sortedLT_sort.pairwise
  intro p
  have take : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le List.length_finRange.le
  rw [names,take,List.mem_filter,marked_iff h,Finset.mem_sort]
  simp

theorem assign_step (bits : Array ℕ) {i : ℕ} (hi : i < n)
    (h : Numbered (names bits n i) s) :
    Numbered (names bits n (i+1)) (assign bits i s).1 ∧ (assign bits i s).2 ≤ 10 := by
  rw [assign,branch,names_step bits hi]
  cases test : (isMarked bits i).1 with
  | false => exact ⟨h,show 4 ≤ 10 by decide⟩
  | true =>
    have uniq := (names_order bits n (i+1)).nodup
    rw [names_step bits hi,ite_eq_left test] at uniq
    have fresh : (⟨i,hi⟩ : Fin n) ∉ names bits n i := by
      intro m
      exact (List.nodup_append.mp uniq).2.2 _ m _ List.mem_cons_self rfl
    exact ⟨h.more fresh ((names_le bits n i).trans_lt hi), le_rfl⟩

/-- The increasing numberings computed by the array scan. -/
abbrev Indexed (S : Finset (Fin n)) := Numbered (S.sort (· ≤ ·))

theorem number_spec {bits : Array ℕ} (h : Represents S bits) :
    Indexed S (number bits).1 ∧ (number bits).2 ≤ 7+18*n := by
  have init : Numbered (names bits n 0) (0,Array.replicate n 0,Array.replicate n 0) :=
    ⟨rfl,Array.size_replicate,Array.size_replicate,by simp [names],by simp [names]⟩
  obtain ⟨ok,cost⟩ := loop_bound (fun i => Numbered (names bits n i))
    (n := n) (c := 10) (body := assign bits) init
    (fun _ hi _ hs => assign_step bits hi hs)
  rw [names_eq h] at ok
  simp only [number,Cost.bind,size,h.size,alloc]
  exact ⟨ok,by omega⟩

theorem Indexed.card (h : Indexed S s) : s.1 = S.card :=
  h.count.trans (Finset.length_sort _)

theorem Indexed.original (h : Indexed S s) (i : Fin S.card) :
    load s.2.1 i.val = (S.orderEmbOfFin rfl i).val := by
  rw [S.orderEmbOfFin_apply]
  exact Numbered.original h i.val (by simp)

theorem Indexed.rank (h : Indexed S s) (p : ↥S) :
    load s.2.2 p.val.val = ((S.orderIsoOfFin rfl).symm p).val := by
  let i := (S.orderIsoOfFin rfl).symm p
  have eq : S.orderEmbOfFin rfl i = p.val :=
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply p)
  rw [← eq,S.orderEmbOfFin_apply]
  exact Numbered.rank h i.val (by simp)

end GMP.Reduction.ArrayCode
