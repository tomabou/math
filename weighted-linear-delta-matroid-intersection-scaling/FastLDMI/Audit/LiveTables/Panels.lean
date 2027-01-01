import FastLDMI.Audit.LiveTables.Core

/-! Recover the bank guarantee and include every row block of a tall product. -/

namespace FastLDMI.Audit.LiveTables
open MM MM.Schur Coefficients
open MatrixLoops (loads lookup select)
noncomputable section

variable {s : Seed} {g : Kernels} {ε x y z t C S T B : ℝ}

theorem Core.menu (h : Core g ε B C) : Bank.Performance g.menu ε C := by
  refine ⟨h.positive.2,?_,?_⟩
  · intro F _ N m n k p u v w X Y
    have eq := (h.product F p u v w X Y).2.1
    rw [LiveMM.bank_exact] at eq
    exact eq
  · intro F _ N m n k p u v w
    have a := (h.product F p u v w (0 : Rect F m k) (0 : Rect F k n)).2.2.2
    rw [LiveMM.bank_exact,Bank.run_cost] at a
    exact a

open TimeSplit (blocks cutTime)

/-- Setup, row relinking, and all cuts and calls outside the bank. -/
def rowsCost (n m b : ℕ) := 15 + 9*n + blocks n b * (7 + cutTime b m)

theorem panels_time {d : Bank} (a : d.Good) {F : Type} [Field F] {n m p : ℕ}
    (X : Rect F n m) (Y : Rect F m p) :
    let b := TimeSplit.width m p
    (LiveMM.panels d X Y).cost = rowsCost n m b + blocks n b * d.time F b b p m := by
  dsimp only
  rw [LiveMM.panels_exact,TimeSplit.run_eq a]
  simp only [TimeSplit.time,TimeSplit.oneTime,loopCost,rowsCost]
  ring

theorem Core.panels (h : Core g ε B C) {F : Type} [Field F] {n m p : ℕ}
    (X : Rect F n m) (Y : Rect F m p) :
    let b := TimeSplit.width m p
    let r := LiveMM.panels g.menu X Y
    Matrix.of r.value = X * Y ∧
    rowsCost n m b + blocks n b * lookup g.menu b m < r.cost ∧
    (r.cost : ℝ) ≤ (rowsCost n m b : ℝ) + blocks n b * (C * Bank.roof b m ε) := by
  let b := TimeSplit.width m p
  have hm : m ≤ b := le_trans (le_max_left ..) (le_max_right ..)
  have hp : p ≤ b := le_trans (le_max_right ..) (le_max_right ..)
  have hb : 0 < blocks n b := Nat.succ_pos _
  dsimp only
  rw [panels_time h.menu.good]
  refine ⟨?_,Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (MatrixLoops.time_paid ..) hb) _,?_⟩
  · rw [LiveMM.panels_exact,TimeSplit.run_eq h.menu.good]
    rfl
  · rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (h.menu.bound F (TimeSplit.width_pos m p) le_rfl hp hm) (Nat.cast_nonneg _))

end
end FastLDMI.Audit.LiveTables
