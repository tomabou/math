import NR53.TieLabTotal

/-! Count reader charges for complete prefixes. The number of observations is separate from the number of dual moves. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting

section
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k u N r p h : ℕ} {δ P : ℝ} {d : Reader F}
variable {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : Counts} {x y : List (Request F)} {K : Selection p}

structure Usage where
  stages : ℕ
  visits : ℕ
  repairs : ℕ
  price : ℝ

variable {B D : Usage}

end

/-! Numerical rules with and without an exact ordinary call debit the same ledger. -/
section
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k u N r p h : ℕ} {δ P : ℝ} {d : Reader F}
variable {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : Counts} {x y : List (Request F)} {K : Selection p}
variable {B : Usage}

theorem regular_split (q : Y.Ready A c) (m : 0 < Y.live.card)
    (j : Completed A K ∅) (a : Y.live.card ≤ b.area) (l : Z.todo < Y.todo)
    (n : ℕ) :
    (n+1)*(1 + min Z.todo (3*n)) ≤ (n+1)*(b.special + min Y.todo (3*n)) + b.area := by
  by_cases p : Y.live.card ≤ n
  · have := ready_small q j m
    exact le_trans (Nat.mul_le_mul_left (n+1) (by omega)) (Nat.le_add_right _ _)
  · have z : n+1 ≤ b.area := by omega
    have i : min Z.todo (3*n) ≤ b.special + min Y.todo (3*n) := by omega
    rw [Nat.mul_add (n+1) 1, Nat.mul_one,Nat.add_comm (n+1)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ i) z

end

end NR53.Branched.Rescan.Renew
