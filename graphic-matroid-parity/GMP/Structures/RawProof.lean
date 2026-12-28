import GMP.Structures.Raw
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

/-!
# Cell-by-cell correctness of a sparse index array

Storage is supplied separately from the data it denotes. At no point
does a proof require all slots of the supplied storage to be zero.
-/

namespace GMP.Structures.Raw

open Finset

variable {n i j k x : ℕ} {s : State}

theorem start_valid {a : Array ℕ} (h : 3*n ≤ a.size) : Valid n (start a).1 :=
  ⟨h,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem start_empty (a : Array ℕ) (i : ℕ) : value (start a).1 i = 0 := by
  simp [value,Seen,start,Cost.ret]

theorem Valid.full (h : Valid n s) (eq : s.1 = n) (hi : i < n) : Seen s i := by
  let f : Fin n → Fin n := fun j => ⟨key s j, h.within _ (eq.symm ▸ j.isLt)⟩
  have inj : Function.Injective f := by
    intro j k e
    have he : key s j.val = key s k.val := congrArg Fin.val e
    apply Fin.ext
    rw [← h.back j.val (by omega),he,h.back _ (by omega)]
  have surj : Function.Surjective f := by
    by_contra bad
    exact lt_irrefl _ (Fintype.card_lt_of_injective_not_surjective f inj bad)
  obtain ⟨j,hj⟩ := surj ⟨i,hi⟩
  have he : key s j.val = i := congrArg Fin.val hj
  rw [← he,Seen,h.back _ (by omega)]
  exact ⟨by omega,rfl⟩

theorem Valid.slot_lt (h : Valid n s) (hi : i < n) : slot s i < n := by
  unfold slot
  split
  · next seen => exact lt_of_lt_of_le seen.1 h.small
  · next unseen => exact lt_of_le_of_ne h.small (fun e => unseen (h.full e hi))

theorem Valid.next_le (h : Valid n s) (hi : i < n) : next s i ≤ n := by
  have a := h.small
  have b := h.slot_lt hi
  unfold next
  unfold slot at b
  split_ifs at * <;> omega

theorem slot_next (s : State) (i : ℕ) : slot s i < next s i := by
  unfold slot next
  split
  · next h => simpa using h.1
  · exact Nat.lt_succ_self _

theorem first (s : State) (i : ℕ) : s.1 ≤ next s i := Nat.le_add_right _ _

theorem old_of_ne (lt : j < next s i) (ne : j ≠ slot s i) : j < s.1 := by
  unfold next at lt
  unfold slot at ne
  split_ifs at * <;> omega

theorem slot_unique (h : Valid n s) (lt : j < s.1) (at_i : key s j = i) :
    j = slot s i := by
  subst i
  have seen : Seen s (key s j) := by rw [Seen,h.back j lt]; exact ⟨lt,rfl⟩
  simp [slot,seen,h.back j lt]

theorem slot_fresh (hj : j < s.1) (at_j : key s j ≠ i) : j ≠ slot s i := by
  unfold slot
  split
  · next seen =>
    intro h
    exact at_j (h.symm ▸ seen.2)
  · exact hj.ne

private theorem set_cell (a : Array ℕ) (hj : j < a.size) :
    cell (a.setIfInBounds j x) k = if j = k then x else cell a k := by
  simp only [cell,Array.getElem?_setIfInBounds,hj,ite_true]
  split <;> rfl

theorem Valid.store_pos (h : Valid n s) (hi : i < n) (v k : ℕ) :
    pos (store s i v) k = if i = k then slot s i else pos s k := by
  have capacity := h.space
  have lt := h.slot_lt hi
  simp only [pos,store]
  rw [set_cell _ (by simp only [Array.size_setIfInBounds]; omega),
    ite_eq_right (by omega),set_cell _ (by simp only [Array.size_setIfInBounds]; omega),
    ite_eq_right (by omega),set_cell _ (by omega)]
  split_ifs <;> first | rfl | omega

theorem Valid.store_data (h : Valid n s) (hi : i < n) (v k : ℕ) :
    data (store s i v) k = if i = k then v else data s k := by
  have capacity := h.space
  have lt := h.slot_lt hi
  simp only [data,store]
  rw [set_cell _ (by simp only [Array.size_setIfInBounds]; omega),
    ite_eq_right (by omega),set_cell _ (by simp only [Array.size_setIfInBounds]; omega),
    set_cell _ (by omega)]
  split_ifs <;> first | rfl | omega

theorem Valid.store_key (h : Valid n s) (hi : i < n) (v k : ℕ) :
    key (store s i v) k = if slot s i = k then i else key s k := by
  have capacity := h.space
  have lt := h.slot_lt hi
  simp only [key,store]
  rw [set_cell _ (by simp only [Array.size_setIfInBounds]; omega),
    set_cell _ (by simp only [Array.size_setIfInBounds]; omega),set_cell _ (by omega)]
  split_ifs <;> first | rfl | omega

theorem Valid.store_valid (h : Valid n s) (hi : i < n) (v : ℕ) :
    Valid n (store s i v) := by
  refine ⟨by simpa [store] using h.space,h.next_le hi,?_,?_⟩
  · intro j hj
    rw [h.store_key hi]
    split
    · exact hi
    · next hn => exact h.within j (old_of_ne hj (Ne.symm hn))
  · intro j hj
    rw [h.store_key hi]
    split
    · next he => rw [h.store_pos hi,ite_eq_left rfl,he]
    · next hn =>
      have old := old_of_ne hj (Ne.symm hn)
      have ne : i ≠ key s j := fun e => hn (slot_unique h old e.symm).symm
      rw [h.store_pos hi,ite_eq_right ne,h.back j old]

theorem Valid.store_seen (h : Valid n s) (hi : i < n) (v k : ℕ) :
    Seen (store s i v) k ↔ i = k ∨ Seen s k := by
  by_cases he : i = k
  · subst k
    simp [Seen, h.store_pos hi, h.store_key hi]
    exact slot_next s i
  · simp only [Seen,h.store_pos hi,ite_false,h.store_key hi,he,false_or]
    constructor
    · rintro ⟨lt,eq⟩
      split at eq
      · contradiction
      · next hn => exact ⟨old_of_ne lt (Ne.symm hn),eq⟩
    · rintro ⟨lt,eq⟩
      have ne := slot_fresh (i := i) lt (fun b => he (b.symm.trans eq))
      exact ⟨lt.trans_le (first s i),by rw [ite_eq_right (Ne.symm ne),eq]⟩

theorem Valid.store_value (h : Valid n s) (hi : i < n) (v k : ℕ) :
    value (store s i v) k = if i = k then v else value s k := by
  simp only [value,h.store_seen hi,h.store_data hi]
  by_cases e : i = k <;> simp [e]

theorem Valid.write_spec (h : Valid n s) (hi : i < n) (v : ℕ) :
    Valid n (put s i v).1 ∧
    (∀ k, value (put s i v).1 k = if i = k then v else value s k) ∧
    (put s i v).2 = 34 := by
  rw [put_eq]
  exact ⟨h.store_valid hi v,h.store_value hi v,rfl⟩

end GMP.Structures.Raw
