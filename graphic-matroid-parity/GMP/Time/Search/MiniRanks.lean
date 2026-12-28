import GMP.Time.Search.MiniMasks

/-!
# Stable slots and a changing permutation of their scalar keys
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Values := ℕ → ℕ

def ranked (n : ℕ) (r : Values) : Rel := fun i j => i < n ∧ r i = j

structure Sorted (n : ℕ) (v r : Values) : Prop where
  range : ∀ i < n, r i < n
  covers : ∀ j < n, ∃ i < n, r i = j
  order : ∀ i j, i ≤ j → j < n → v (r i) ≤ v (r j)

structure Cut (n : ℕ) (v r : Values) (x p : ℕ) : Prop where
  within : p ≤ n
  less : ∀ i < n, i < p ↔ v (r i) < x

def append (v : Values) (n x : ℕ) : Values := fun i => if i = n then x else v i

def place (p i : ℕ) := if i < p then i else i+1

def splice (r : Values) (n p : ℕ) : Values :=
  fun i => if i = p then n else r (if i < p then i else i-1)

variable {n i j x p : ℕ} {v r : Values}

theorem Sorted.nil (v r : Values) : Sorted 0 v r :=
  ⟨by simp,by simp,by simp⟩

theorem split_rank (hp : p ≤ n) (hi : i < n+1) :
    i = p ∨ ∃ j < n, place p j = i := by
  rcases lt_trichotomy i p with lt|eq|gt
  · exact .inr ⟨i,by omega,by simp [place,lt]⟩
  · exact .inl eq
  exact .inr ⟨i-1,by omega,by unfold place; split <;> omega⟩

theorem place_lt (p : ℕ) (hi : i < n) : place p i < n+1 := by
  unfold place; split <;> omega

theorem splice_self (r : Values) (n p : ℕ) : splice r n p p = n := by simp [splice]

theorem splice_old (r : Values) (n p i : ℕ) : splice r n p (place p i) = r i := by
  have ne : place p i ≠ p := by unfold place; split <;> omega
  rw [splice,ite_eq_right ne]
  congr 1
  unfold place; split_ifs <;> omega

theorem place_order (h : place p i ≤ place p j) : i ≤ j := by
  unfold place at h; split_ifs at h <;> omega

theorem Sorted.splice (s : Sorted n v r) (c : Cut n v r x p) :
    Sorted (n+1) (append v n x) (Mini.splice r n p) := by
  have below (i : ℕ) (h : i < n) : append v n x (r i) = v (r i) :=
    ite_eq_right (s.range _ h).ne
  have last : append v n x n = x := ite_eq_left rfl
  constructor
  · intro i hi
    rcases split_rank c.within hi with rfl|⟨j,hj,rfl⟩
    · rw [splice_self]; exact Nat.lt_succ_self _
    rw [splice_old]; exact Nat.lt_succ_of_lt (s.range _ hj)
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · obtain ⟨i,hi,rfl⟩ := s.covers _ lt
      exact ⟨_,place_lt p hi,splice_old ..⟩
    exact ⟨_,Nat.lt_succ_of_le c.within,splice_self ..⟩
  intro i j le hj
  have hi := le.trans_lt hj
  rcases split_rank c.within hi with rfl|⟨u,hu,rfl⟩ <;>
    rcases split_rank c.within hj with rfl|⟨w,hw,rfl⟩
  · exact le_rfl
  · rw [splice_self,splice_old,last,below _ hw]
    exact le_of_not_gt fun lt => by
      have := (c.less _ hw).mpr lt
      unfold place at le; split at le <;> omega
  · rw [splice_old,splice_self,below _ hu,last]
    exact ((c.less _ hu).mp (by unfold place at le; split at le <;> omega)).le
  rw [splice_old,splice_old,below _ hu,below _ hw]
  exact s.order _ _ (place_order le) hw

end GMP.Search.Mini

