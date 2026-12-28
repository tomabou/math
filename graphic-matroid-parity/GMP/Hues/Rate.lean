import GMP.Hues.Full
import GMP.Time.Search.Compact
import GMP.Panels.Schedule.Budget

/-!
# One-time payment for all deletions and merges
-/

namespace GMP.Hues

open GMP.Panels GMP.Shell.Meta GMP.Search GMP.Search.Ordered.Input

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}

theorem shape (size : Schedule.Compact n m) : Budget.Shape n m 0 :=
  ⟨size.npos,size.mpos,size.reduced,size.finite,Nat.sqrt_pos.mpr size.npos⟩

theorem rows (size : Schedule.Compact n m) : numRows n m + 1 ≤ 47 * (m * Time.width n) := by
  have := (shape size).bound
  have := size.product
  have := size.mpos
  omega

theorem opening (size : Schedule.Compact n m) :
    let N := numRows n m
    52*N+19+40*(N*N.log2) ≤ 62000 * (m * Time.width n) := by
  have small := rows size
  have bill := Nat.mul_le_mul (shape size).bound (shape size).old
  rw [Nat.mul_mul_mul_comm] at bill
  dsimp only
  omega

theorem start_le (size : Schedule.Compact n m) (h : FrozenChart G s t k a) :
    let v := start h.pack.1.1
    v.1.1 = h.pack.1.1 ∧ Valid (h.atStart true) v.1.2 ∧
      v.2 + bank (h.atStart true) v.1.2 ≤ 62000 * (m * Time.width n) := by
  obtain ⟨eq,ok,bill⟩ := start_spec h
  exact ⟨eq,ok,bill.trans (opening size)⟩

end GMP.Hues
