import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Nested periodic intervals

A width U divides its parent width W. A boundary is counted at
the transition from t to t+1. The reserve for a bypass pays for
every remaining child closing and opening. All counters here
are ghost quantities for the amortized analysis.
-/

namespace GMP.Queries.Epoch

open Finset

def pulse (W t : ℕ) : ℕ := if W ∣ t+1 then 1 else 0

def base (W t : ℕ) := (t/W)*W
def limit (W t : ℕ) := (t/W+1)*W
def remaining (W t : ℕ) := limit W t - t

def tickets (W U t : ℕ) := limit W t / U - t/U

structure Nested (A W U : ℕ) : Prop where
  parent : 0 < W
  child : 0 < U
  divides : U ∣ W
  ratio : W ≤ A*U

variable {A W U t : ℕ}

theorem pulse_sum (W T : ℕ) : ∑ i ∈ range T, pulse W i = T/W := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ,ih,Nat.succ_div,pulse]

theorem pulse_mul_sum (W T x : ℕ) : (∑ i ∈ range T, pulse W i*x) = T/W*x := by
  rw [← sum_mul,pulse_sum]

theorem bounds (h : 0 < W) (t : ℕ) : base W t ≤ t ∧ t < limit W t := by
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)⟩

theorem remaining_le (h : 0 < W) (t : ℕ) : remaining W t ≤ W := by
  have u := (bounds h t).1
  unfold remaining base limit at *
  rw [Nat.succ_mul]
  omega

theorem base_step (e : ¬ W ∣ t+1) : base W (t+1) = base W t := by
  rw [base,base,Nat.succ_div_of_not_dvd e]

theorem remaining_step (h : 0 < W) (e : ¬ W ∣ t+1) :
    remaining W (t+1)+1 = remaining W t := by
  have u := (bounds h t).2
  unfold remaining limit at *
  rw [Nat.succ_div_of_not_dvd e]
  omega

theorem Nested.positive (p : Nested A W U) (t : ℕ) : 0 < tickets W U t := by
  have r : U ∣ limit W t := p.divides.trans (dvd_mul_left _ _)
  have h : t/U < limit W t / U :=
    (Nat.div_lt_iff_lt_mul p.child).mpr (by rw [Nat.div_mul_cancel r]; exact (bounds p.parent t).2)
  exact Nat.sub_pos_of_lt h

theorem Nested.bound (p : Nested A W U) (t : ℕ) : tickets W U t ≤ A := by
  have s : limit W t ≤ t+A*U := by
    have a := (remaining_le p.parent t).trans p.ratio
    unfold remaining at a
    omega
  have q : limit W t / U ≤ (t+A*U)/U := Nat.div_le_div_right s
  rw [Nat.add_mul_div_right _ _ p.child] at q
  exact Nat.sub_le_iff_le_add.mpr (by omega)

theorem Nested.spend (p : Nested A W U) (e : ¬ W ∣ t+1) :
    tickets W U (t+1)+pulse U t = tickets W U t := by
  have h := p.positive t
  unfold tickets limit at *
  rw [Nat.succ_div_of_not_dvd e,Nat.succ_div]
  unfold pulse
  split <;> omega

end GMP.Queries.Epoch
