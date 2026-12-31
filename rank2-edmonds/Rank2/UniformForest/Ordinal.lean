import Rank2.UniformForest.Sweep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting-sort addresses. A row with no owner is absent from the
packed array. Every occupied bucket has its own contiguous interval,
and the order inside it is the original increasing order. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Slots
abbrev Owners (n m : ℕ) := Vector (Option (Fin m)) n

open Finset

def atKey (x : Owners n m) (j : ℕ) : Option ℕ :=
  if h : j < n then (x.get ⟨j,h⟩).map Fin.val else none

def seen (x : Owners n m) (r k : ℕ) :=
  ∑ j ∈ range k, if atKey x j = some r then 1 else (0 : ℕ)

def start (x : Owners n m) (u : ℕ) := ∑ r ∈ range u, seen x r n

def place (x : Owners n m) (r : Fin m) (i : Fin n) :=
  start x r.val + seen x r.val i.val

variable {x : Owners n m} {i j : Fin n} {r s : Fin m}

theorem key_eq (x : Owners n m) (i : Fin n) (r : Fin m) :
    atKey x i.val = some r.val ↔ x.get i = some r := by
  rw [atKey,dite_eq_left i.isLt]
  cases h : x.get i <;> simp [Fin.ext_iff]

@[simp] theorem seen_zero (x : Owners n m) (u : ℕ) : seen x u 0 = 0 := by simp [seen]
@[simp] theorem start_zero (x : Owners n m) : start x 0 = 0 := by simp [start]

theorem seen_step (x : Owners n m) (r : Fin m) (i : Fin n) :
    seen x r.val (i.val+1) = seen x r.val i.val + if x.get i = some r then 1 else 0 := by
  simp only [seen,sum_range_succ,key_eq]

theorem start_step (x : Owners n m) (u : ℕ) :
    start x (u+1) = start x u + seen x u n := sum_range_succ _ _

theorem seen_mono (x : Owners n m) (u : ℕ) : Monotone (seen x u) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

theorem start_mono (x : Owners n m) : Monotone (start x) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

theorem seen_lt (hi : x.get i = some r) {u : ℕ} (hu : i.val < u) :
    seen x r.val i.val < seen x r.val u := by
  have h := seen_mono x r.val (show i.val+1 ≤ u from hu)
  rw [seen_step,ite_eq_left hi] at h
  exact h

theorem seen_hit (x : Owners n m) (r : Fin m) {u k : ℕ}
    (hu : u ≤ n) (hk : k < seen x r.val u) :
    ∃ i : Fin n, i.val < u ∧ x.get i = some r ∧ seen x r.val i.val = k := by
  induction u with
  | zero => simp at hk
  | succ u ih =>
    let i : Fin n := ⟨u,hu⟩
    by_cases h : k < seen x r.val u
    · obtain ⟨j,hj,hs,ht⟩ := ih (by omega) h
      exact ⟨j,by omega,hs,ht⟩
    change k < seen x r.val (i.val+1) at hk
    rw [seen_step] at hk
    change ¬ k < seen x r.val i.val at h
    split at hk
    next he => exact ⟨i,Nat.lt_succ_self _,he,by omega⟩
    omega

theorem seen_inj (hi : x.get i = some r) (hj : x.get j = some r)
    (e : seen x r.val i.val = seen x r.val j.val) : i = j := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact ((seen_lt hi h).ne e).elim
  · exact Fin.ext h
  exact ((seen_lt hj h).ne e.symm).elim

theorem total (x : Owners n m) : start x m ≤ n := by
  unfold start seen
  rw [sum_comm]
  refine le_trans (b:=∑ _j ∈ range n, (1 : ℕ)) (sum_le_sum fun j _ => ?_) (by simp)
  cases e : atKey x j with
  | none => simp
  | some r =>
    by_cases hr : r ∈ range m
    · rw [sum_eq_single r]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · exact fun h => (h hr).elim
    · have h : ∀ k ∈ range m, r ≠ k := fun _ hi he => hr (he.symm ▸ hi)
      rw [sum_eq_zero (fun k hk => by simp [h k hk])]
      omega

end Slots
end Rank2.UniformForest
