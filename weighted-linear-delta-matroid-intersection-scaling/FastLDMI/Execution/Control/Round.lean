import FastLDMI.Execution.Control.Power

/-! The square-root scan never increments past the target. The reciprocal power scan never doubles a candidate above twice the target. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

theorem ceiling_safe (p : 0 < v) (w : v ≤ n) (hn : n ≤ b) (hs : v*v ≤ b) :
    Safe b (ceilingCode n) v := by
  apply Safe.forward (ok:=fun z => z ≤ v) hn (Safe.low (by omega)) p
  intro y i hy
  have e := hy.trans (w.trans hn)
  have q := (Nat.mul_le_mul hy hy).trans hs
  constructor
  · apply Safe.branch
    · exact (Safe.right.times Safe.right e e q).lt Safe.left.fst q (w.trans hn)
    · intro h
      change y*y < v at h
      have := Nat.le_mul_self y
      exact Safe.right.plus (Safe.low (by omega)) (show y+1 ≤ b by omega)
    · exact fun _ => Safe.right
  · change (if y*y < v then y+1 else y) ≤ v
    have := Nat.le_mul_self y
    split <;> omega

def RoofOK (n D y : ℕ) := 0 < y ∧ y ≤ 2*n ∧ y^D ≤ 2^D*n

theorem roof_start (p : 0 < n) : RoofOK n D 1 := by
  refine ⟨by decide,by omega,?_⟩
  rw [one_pow]
  exact Nat.mul_pos (by positivity) p

theorem roof_step {y : ℕ} (d : 0 < D) (h : RoofOK n D y) :
    RoofOK n D (if y^D < n then 2*y else y) := by
  split
  next small =>
    have := Nat.le_self_pow d.ne' y
    refine ⟨Nat.mul_pos (by decide) h.1,by omega,?_⟩
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ small.le
  exact h

theorem roof_bounds (p : 0 < n) (d : 0 < D) : RoofOK n D (roof n D n) := by
  unfold roof
  generalize List.finRange n = l
  induction l using List.reverseRecOn with
  | nil => exact roof_start p
  | append_singleton l i ih =>
    rw [List.foldl_append]
    exact roof_step d ih

theorem roof_safe (p : 0 < n) (d : 0 < D)
    (hn : 2*n ≤ b) (hs : 2^D*n ≤ b) : Safe b (roofCode n D) n := by
  apply Safe.forward (ok:=RoofOK n D) (by omega) (Safe.low (by omega)) (roof_start p)
  intro y i hy
  have e := hy.2.1.trans hn
  have q := hy.2.2.trans hs
  refine ⟨?_,roof_step d hy⟩
  apply Safe.branch
  · exact (power_safe Safe.right hy.1 le_rfl e q).lt Safe.left.fst q (show n ≤ b by omega)
  · intro hl
    change y^D < n at hl
    have h := Nat.le_self_pow d.ne' y
    exact (Safe.low (by omega)).times Safe.right (by omega) e (show 2*y ≤ b by omega)
  · exact fun _ => Safe.right

end FastLDMI.Steps.Arithmetic
