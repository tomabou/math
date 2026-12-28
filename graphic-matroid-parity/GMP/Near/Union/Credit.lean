import GMP.Near.Union.Cache

/-!
# At most two expensive misses per node and index

Only a single scalar cell is changed on a miss. Its contribution
to the potential strictly decreases, independently of future
deletions and color merges.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

def mark (g : Graph) (a : Cache) (l d u : ℕ) :=
  put g a l u (advance d (tag g a l u))

variable {E : Type} {W : World E} {g : Graph} {a : Cache} {i j t l d u v : ℕ}

theorem credit_le (a : Cache) : credit a ≤ 2*a.size := by
  have high : ∀ i ∈ Finset.range a.size, score (load a i) ≤ 2 := by
    intro i _
    unfold score
    split_ifs <;> decide
  have bound := Finset.sum_le_card_nsmul _ _ _ high
  simpa only [credit,Finset.card_range,smul_eq_mul,Nat.mul_comm] using bound

theorem credit_lt (hi : i < a.size) (less : score v < score (load a i)) :
    credit (a.setIfInBounds i v) < credit a := by
  let S := Finset.range a.size
  have mem : i ∈ S := Finset.mem_range.mpr hi
  let f := fun j => score (load a j)
  let b := fun j => score (load (a.setIfInBounds i v) j)
  have same : (S.erase i).sum b = (S.erase i).sum f := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold b f
    rw [other_put (Finset.mem_erase.mp hj).1.symm]
  have lt : b i < f i := by
    unfold b f
    rwa [get_put hi]
  unfold credit
  rw [Array.size_setIfInBounds]
  change S.sum b < S.sum f
  rw [← S.sum_erase_add b mem,← S.sum_erase_add f mem,same]
  exact Nat.add_lt_add_left lt _

theorem mark_other (hu : Valid (count g) u) (hv : Valid (count g) v) (ne : v ≠ u) :
    tag g (mark g a l d u) l v = tag g a l v :=
  other_put (fun eq => ne (address_injective hu hv eq).2.symm)

theorem Stored.miss (s : Stored W a) (hl : l < W.copies) (hd : d ≤ W.references)
    (hu : Valid (count W.g) u) (no : ¬Blocked W d (tag W.g a l u))
    (failed : ∀ i, ¬W.Wants l d u i) :
    Stored W (mark W.g a l d u) ∧ credit (mark W.g a l d u) < credit a := by
  have lt := (address_lt hl hu).trans_eq s.size.symm
  exact ⟨s.write hl hu ((s.ok _ hl _ hu).miss hd no failed),credit_lt lt (drops no)⟩

end GMP.Near.Union
