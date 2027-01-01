import FastLDMI.Blocking.Tally
import FastLDMI.Blocking.Loop

/-!
Enumerating a finite index range once. The produced list is in
descending order. Bounds use the sum of individual work charges,
rather than the product of two maximal list lengths.
-/

namespace FastLDMI.Blocking.Sparse
open MM Forest Finset

def indices (n : ℕ) : (k : ℕ) → k ≤ n → Result (List (Fin n))
  | 0,_ => ⟨[],1+1+1⟩
  | k+1,h =>
    let t := indices n k (by omega)
    ⟨⟨k,h⟩::t.value,1+1+1+1+t.cost+1+3⟩

theorem indices_spec (n k : ℕ) (h : k ≤ n) :
    let r := indices n k h
    (∀ i : Fin n, i ∈ r.value ↔ i.val < k) ∧ r.value.Nodup ∧
      r.value.length = k ∧ r.cost = 3+8*k := by
  induction k with
  | zero => simp [indices]
  | succ k ih =>
    obtain ⟨m,d,l,c⟩ := ih (by omega)
    simp only [indices,List.mem_cons,List.nodup_cons,List.length_cons,m,d,l,c]
    refine ⟨fun i => ?_,?_⟩
    · simp only [Fin.ext_iff]; omega
    simp; omega

def every (n : ℕ) : Result (List (Fin n)) := indices n n le_rfl

theorem every_mem (n : ℕ) (i : Fin n) : i ∈ (every n).value :=
  ((indices_spec n n le_rfl).1 i).mpr i.isLt

theorem every_nodup (n : ℕ) : (every n).value.Nodup :=
  (indices_spec n n le_rfl).2.1

theorem every_length (n : ℕ) : (every n).value.length = n :=
  (indices_spec n n le_rfl).2.2.1

theorem every_cost (n : ℕ) : (every n).cost = 3+8*n :=
  (indices_spec n n le_rfl).2.2.2

theorem every_tally {n : ℕ} (w : Fin n → ℕ) :
    tally (every n).value w = ∑ i, w i := by
  have eq : (every n).value.toFinset = univ := by ext i; simp [every_mem]
  rw [tally,← List.sum_toFinset w (every_nodup n),eq]

theorem every_bound (n : ℕ) : (every n).cost ≤ (1+n)*Step.fee n := by
  rw [every_cost]
  have h := Nat.mul_le_mul_left (1+n) (fee_ge n)
  omega

end FastLDMI.Blocking.Sparse
