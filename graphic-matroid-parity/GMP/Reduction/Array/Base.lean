import GMP.Time.Program
import GMP.Reduction.Pack

/-!
# Scalar-array loop invariants

Auxiliary notation in this file reads the denotation of a scalar array in
proofs. All operational definitions use the charged GMP.Cost primitives.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def load (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

theorem load_write (a : Array ℕ) (i v j : ℕ) (hi : i < a.size) :
    load (a.setIfInBounds i v) j = if i = j then v else load a j := by
  simp only [load,Array.getElem?_setIfInBounds,hi,ite_true]
  split <;> rfl

theorem load_replicate (n i : ℕ) : load (Array.replicate n 0) i = 0 := by
  rw [load,Array.getElem?_replicate]
  split <;> rfl

theorem load_eq {a : Array ℕ} {i : ℕ} (hi : i < a.size) : load a i = a[i] := by
  rw [load,Array.getElem?_eq_getElem hi]
  rfl

theorem take_succ {a : Array ℕ} {i : ℕ} (hi : i < a.size) :
    a.toList.take (i+1) = a.toList.take i ++ [load a i] := by
  rw [List.take_add_one,Array.getElem?_toList,load_eq hi,Array.getElem?_eq_getElem hi]
  rfl

theorem get_load (a : Array ℕ) (i : ℕ) (hi : i < a.size) :
    a.toList[i]? = some (load a i) := by
  rw [Array.getElem?_toList,load_eq hi,Array.getElem?_eq_getElem hi]

/-- A Hoare-style rule combining an invariant and a scalar-operation budget. -/
theorem loop_bound {α : Type} {init : α} {n c : ℕ}
    {body : ℕ → α → Run α} (P : ℕ → α → Prop)
    (start : P 0 init)
    (step : ∀ i < n, ∀ x, P i x → P (i+1) (body i x).1 ∧ (body i x).2 ≤ c) :
    P n (loop n body init).1 ∧ (loop n body init).2 ≤ 1+n*(c+2) := by
  have run (k : ℕ) (hk : k ≤ n) :
      P k (loop k body init).1 ∧ (loop k body init).2 ≤ 1+k*(c+2) := by
    induction k with
    | zero => exact ⟨start,by simp⟩
    | succ k ih =>
      obtain ⟨ok,prior⟩ := ih (by omega)
      obtain ⟨next,cost⟩ := step k hk _ ok
      rw [loop_succ]
      exact ⟨next,by dsimp only; rw [Nat.succ_mul]; omega⟩
  exact run n le_rfl

/-- Digits are charged scalar code, called on original input positions. -/
abbrev Digit := ℕ → Run ℕ

namespace Buckets

variable (d : Digit) (xs : List ℕ)

def bucket (i : ℕ) := xs.filter fun x => (d x).1 == i
def offset (i : ℕ) := (xs.filter fun x => decide ((d x).1 < i)).length
def all (n : ℕ) := (List.range n).flatMap (bucket d xs)

theorem offset_zero : offset d xs 0 = 0 := by simp [offset]

theorem offset_succ (i : ℕ) :
    offset d xs (i+1) = offset d xs i + (bucket d xs i).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold offset bucket at *
    rcases lt_trichotomy (d x).1 i with h|h|h
    · simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq]
      rw [ite_eq_left (by omega),ite_eq_left h,ite_eq_right h.ne]
      simp only [List.length_cons,ih]
      omega
    · simp [h] at ih ⊢
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h.ne']
      exact ih

theorem offset_le (i : ℕ) : offset d xs i ≤ xs.length := List.length_filter_le _ _

theorem offset_top {n : ℕ} (valid : ∀ x ∈ xs, (d x).1 < n) : offset d xs n = xs.length := by
  rw [offset,List.filter_eq_self.mpr (fun x hx => decide_eq_true (valid x hx))]

theorem offset_mono : Monotone (offset d xs) :=
  monotone_nat_of_le_succ (fun i => by rw [offset_succ]; exact Nat.le_add_right _ _)

theorem all_succ (i : ℕ) : all d xs (i+1) = all d xs i ++ bucket d xs i := by
  simp [all,List.range_succ]

theorem all_length (i : ℕ) : (all d xs i).length = offset d xs i := by
  induction i with
  | zero => exact (offset_zero d xs).symm
  | succ i ih => rw [all_succ,List.length_append,ih,offset_succ]

theorem within {i j k : ℕ} (hi : i < j) (hk : k < (bucket d xs i).length) :
    offset d xs i + k < offset d xs j := by
  have h := offset_mono d xs hi
  rw [offset_succ] at h
  omega

theorem slot_lt {i k : ℕ} (hk : k < (bucket d xs i).length) :
    offset d xs i + k < xs.length :=
  (within d xs (Nat.lt_succ_self i) hk).trans_le (offset_le d xs _)

theorem slot_ne {i j p q : ℕ} (ne : i ≠ j)
    (hp : p < (bucket d xs i).length) (hq : q < (bucket d xs j).length) :
    offset d xs i+p ≠ offset d xs j+q := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ((within d xs h hp).trans_le (Nat.le_add_right _ q)).ne
  · exact ((within d xs h hq).trans_le (Nat.le_add_right _ p)).ne'

theorem locate {n j : ℕ} (hj : j < offset d xs n) :
    ∃ i < n, ∃ p < (bucket d xs i).length,
      j = offset d xs i + p ∧ (all d xs n)[j]? = (bucket d xs i)[p]? := by
  induction n with
  | zero => rw [offset_zero] at hj; omega
  | succ n ih =>
    rw [all_succ]
    by_cases lt : j < offset d xs n
    · obtain ⟨i,hi,p,hp,eq,e⟩ := ih lt
      rw [List.getElem?_append_left (by rw [all_length]; exact lt)]
      exact ⟨i,by omega,p,hp,eq,e⟩
    · rw [offset_succ] at hj
      rw [List.getElem?_append_right (by rw [all_length]; omega),all_length]
      exact ⟨n,by omega,j-offset d xs n,by omega,by omega,rfl⟩

end Buckets
end GMP.Reduction.ArrayCode
