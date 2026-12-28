import GMP.Stable.Loops

namespace GMP.Reduction.ArrayCode.Exact

open Cost

variable {n m : ℕ}

/-- Recover the number of positive tests from the marked subset.
The scan may use any permutation of the universe. -/
theorem hits_perm {f : Flag} {S : Finset (Fin m)} {ps : List (Fin m)}
    (perm : ps.Perm (List.finRange m))
    (test : ∀ i, ∀ hi : i < ps.length, (f i).1 = true ↔ ps[i] ∈ S) :
    hits f m = S.card := by
  let p : Fin m → Bool := fun i => decide (i ∈ S)
  have initialSegment (k) (hk : k ≤ ps.length) :
      hits f k = ((ps.take k).filter p).length := by
    induction k with
    | zero => simp [hits]
    | succ k ih =>
      have lt : k < ps.length := hk
      have same : p ps[k] = (f k).1 :=
        Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (test k lt).symm)
      rw [hits,ih lt.le,List.take_succ_eq_append_getElem lt,List.filter_append,
        List.length_append,List.filter_cons,same]
      cases (f k).1 <;> simp
  have eq : (ps.filter p).toFinset = S := by
    ext q
    simp [p,perm.mem_iff]
  have nd := (perm.nodup_iff.mpr (List.nodup_finRange m)).filter p
  have sz := perm.length_eq.trans List.length_finRange
  rw [← congrArg (hits f) sz,initialSegment _ le_rfl,List.take_of_length_le le_rfl,
    ← List.toFinset_card_of_nodup nd,eq]

theorem hits_marked {a : Array ℕ} {S : Finset (Fin m)} (h : Represents S a) :
    hits (isMarked a) m = S.card := by
  refine hits_perm (List.Perm.refl (List.finRange m)) (fun i hi => ?_)
  have lt : i < m := by simpa using hi
  simpa using marked_iff h ⟨i,lt⟩

/-- Every retained pair tests positive at its four endpoint slots,
independently of any collisions between endpoint values. -/
theorem slots (a : Array ℕ) (m : ℕ) :
    hits (activeSlot a) (4*m) = 4*hits (isMarked a) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have step (i : ℕ) (h : i < 4) :
        (activeSlot a (4*m+i)).1 = (isMarked a m).1 := by
      change (isMarked a ((4*m+i)/4)).1 = _
      rw [show (4*m+i)/4 = m by omega]
    have start := step 0 (by decide)
    rw [Nat.add_zero] at start
    rw [Nat.mul_succ,hits,hits,hits,hits,ih,hits,start,
      step 1 (by decide),step 2 (by decide),step 3 (by decide)]
    omega

end GMP.Reduction.ArrayCode.Exact
