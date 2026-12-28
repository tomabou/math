import GMP.Time.Search.Shift
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paying for member moves

Each vertex starts with a logarithmic allowance. On moving from a
smaller class to a larger class, its binary rank increases by at
least one. The potential does not depend on previous execution data.
-/

namespace GMP.Search.Union

def spare (d : Data) (N x : ℕ) := Nat.log 2 N - Nat.log 2 (d.volume x)

def potential (d : Data) (N : ℕ) :=
  10 * ∑ x ∈ Finset.range N, spare d N x

theorem potential_bound (d : Data) (N : ℕ) :
    potential d N ≤ 10*(N * Nat.log 2 N) := by
  apply Nat.mul_le_mul_left
  exact (Finset.sum_le_sum (s := Finset.range N)
    (f := spare d N) (g := fun _ => Nat.log 2 N) (fun _ _ => Nat.sub_le _ _)).trans (by simp)

variable {d : Data} {N i j k x : ℕ}

theorem Valid.rank_bound (v : Valid d N) (hx : x < N) :
    Nat.log 2 (d.volume x) ≤ Nat.log 2 N :=
  Nat.log_mono_right (v.count_le (v.bound _ hx))

theorem in_range (v : Valid d N) (hi : i < N) :
    (∑ x ∈ Finset.range N, if x ∈ (d.bag i).toList then 1 else 0) = d.count i := by
  have eq : (Finset.range N).filter (fun x => x ∈ (d.bag i).toList) = (d.bag i).toList.toFinset := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
    exact and_iff_right_of_imp (fun h => ((v.exactBag i hi x).mp h).1)
  rw [Finset.sum_boole,eq,List.toFinset_card_of_nodup (v.unique i hi),Array.length_toList]
  rfl

theorem pay (v : Valid d N) (hi : i < N) (hj : j < N) (le : d.count i ≤ d.count j)
    (valid : Valid (shift d i j k) N) :
    10*d.count i + potential (shift d i j k) N ≤ potential d N := by
  unfold potential
  rw [← Nat.mul_add,← in_range v hi,← Finset.sum_add_distrib]
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro x hx
  have h := Finset.mem_range.mp hx
  have mx := valid.rank_bound h
  unfold spare
  split
  · next mem =>
    have jump := shift_doubles v hi hj k le mem
    rw [Nat.mul_comm] at jump
    have inc := Nat.log_mono_right (b := 2) jump
    rw [Nat.log_mul_base Nat.one_lt_two (v.nonempty h).ne'] at inc
    omega
  have inc := Nat.log_mono_right (b := 2) (shift_mono v hi hj k h)
  omega

end GMP.Search.Union
