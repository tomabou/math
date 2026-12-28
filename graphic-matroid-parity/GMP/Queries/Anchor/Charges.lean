import GMP.Queries.Anchor.Tracked
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paying for future threshold scans at the opening

The channel budgets are proof data. The program can scan the same
chunk many times and can encounter any number of obsolete slots.
The bound applies to every such visit, even one that fails to move
a row. Its proof needs only the sorted occurrence counts.
-/

namespace GMP.Queries.Anchor

open Ordered (Table rank total count)
open Finset

abbrev Fuel := ℕ → ℕ

def chunk (t : Table) (L H c : ℕ) := 2 * total t (low L c) (high L c) / H

def charge (t : Table) (C L H : ℕ) (u : Fuel) (b : ℕ) :=
  ∑ c ∈ range C, u c * chunk t L H c * b

def Bounded (u : Fuel) (C H a k : ℕ) := ∀ c < C, u c*a ≤ k*H

variable {A : Type} {t : Table} {C L H d a k w b c q : ℕ}
  {x : Multiset (Entry A d)} {u v : Fuel}

theorem total_le (h : Ordered.Valid t) (L C : ℕ) :
    (∑ c ∈ range C, total t (low L c) (high L c)) ≤ count t := by
  suffices ∀ j, (∑ c ∈ range j, total t (low L c) (high L c)) ≤ rank t (j*L) from
    (this C).trans (h.bound _)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,total]
    have l : rank t (low L j) ≤ rank t (high L j) := h.mono (Nat.mul_le_mul_right _ j.le_succ)
    unfold low high at *
    omega

theorem Listed.charge (f : Listed t x L)
    (h : Bounded u C H a k) (cost : b ≤ a*w) :
    charge t C L H u b ≤ x.card * (2^(d+1) * (k*2*w)) := by
  calc
    _ ≤ ∑ c ∈ range C, total t (low L c) (high L c) * (k*2*w) := by
      apply sum_le_sum
      intro c hc
      have e := h c (mem_range.mp hc)
      have z : chunk t L H c * H ≤ 2 * total t (low L c) (high L c) :=
        Nat.div_mul_le_self _ _
      calc
        _ ≤ u c * chunk t L H c * (a*w) := Nat.mul_le_mul_left _ cost
        _ = (u c*a)*chunk t L H c*w := by ring
        _ ≤ (k*H)*chunk t L H c*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)
        _ = k*(chunk t L H c * H)*w := by ring
        _ ≤ k*(2*total t (low L c) (high L c))*w :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)
        _ = _ := by ring
    _ = (∑ c ∈ range C, total t (low L c) (high L c)) * (k*2*w) := (sum_mul _ _ _).symm
    _ ≤ count t * (k*2*w) := Nat.mul_le_mul_right _ (total_le f.valid L C)
    _ = _ := by rw [f.size,Nat.mul_assoc]

def Spends (u v : Fuel) (C c : ℕ) :=
  c < C ∧ ∀ j < C, v j + (if j = c then 1 else 0) ≤ u j

theorem Spends.decrease (a : Spends u v C c) (pos : 0 < H) (t : Table) (L q b : ℕ) :
    charge t C L H v b + Ordered.length t (low L c) (high L c) H (low L c+q) * b ≤
    charge t C L H u b := by
  have m : Ordered.length t (low L c) (high L c) H (low L c+q) ≤ chunk t L H c :=
    (Nat.le_div_iff_mul_le pos).mpr (Ordered.scan_bound _ _ _ _ _)
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right b m) _) ?_
  let f j := (if j = c then 1 else 0) * chunk t L H j * b
  have eq : (∑ j ∈ range C, f j) = chunk t L H c*b := by
    simp [f,ite_mul,a.1]
  unfold charge
  rw [← eq,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  unfold f
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.2 j (mem_range.mp hj)))

end GMP.Queries.Anchor
