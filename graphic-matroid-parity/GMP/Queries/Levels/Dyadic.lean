import GMP.Queries.Epoch.Calendar
import Mathlib.Data.Nat.Log

/-!
# Dyadic rounding and a bounded number of depths

The nominal horizon is rounded up to a power of two. Widths are
powers of two too, including repeated widths at the top. The same
proof applies to either half of the schedule in J3.
-/

namespace GMP.Queries.Levels

variable {p w j : ℕ}

def height (p : ℕ) := Nat.clog 2 p
def extent (p : ℕ) := 2^height p
def half (t : ℕ) := (t+1)/2
def stride (w : ℕ) := (w+4095)/4096

theorem round (p : ℕ) : p ≤ extent p := Nat.le_pow_clog (by decide) p

theorem rounded (e : 0 < p) : extent p ≤ 2*p := by
  cases h : height p with
  | zero => rw [extent,h,pow_zero]; omega
  | succ i =>
    have z : 2^i < p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (by change i < height p; omega)
    rw [extent,h,pow_succ]
    omega

theorem half_lt (j : ℕ) : half j ≤ j := by unfold half; omega

theorem square (j : ℕ) : 2^j ≤ (2:ℕ)^half j * 2^half j := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold half; omega)

theorem square_le (j : ℕ) : (2:ℕ)^half j * 2^half j ≤ 2*2^j := by
  rw [← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold half; omega)

theorem covers (w : ℕ) : w ≤ stride w*4096 := by unfold stride; omega

theorem stride_le (w : ℕ) : stride w ≤ w := by unfold stride; omega

theorem stride_pos (e : 0 < w) : 0 < stride w := by unfold stride; omega

structure Ladder where
  low : ℕ
  top : ℕ
  step : ℕ
  order : low ≤ top

namespace Ladder

def atDepth (s : Ladder) (j : ℕ) := min s.top (s.low+s.step*j)
def width (s : Ladder) (j : ℕ) := 2^s.atDepth j
def branch (s : Ladder) := 2^s.step

theorem floor (s : Ladder) : s.width 0 = 2^s.low := by
  simp [width,atDepth,s.order]

theorem cap (s : Ladder) (h : s.top ≤ s.step*j) : s.width j = 2^s.top := by
  rw [width,atDepth,min_eq_left (by omega)]

theorem inside (s : Ladder) (j : ℕ) : 2^s.low ≤ s.width j ∧ s.width j ≤ 2^s.top := by
  have a := s.order
  unfold width atDepth
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem nested (s : Ladder) (j : ℕ) :
    Epoch.Nested s.branch (s.width (j+1)) (s.width j) := by
  have up : s.atDepth j ≤ s.atDepth (j+1) := by unfold atDepth; rw [Nat.mul_succ]; omega
  have step : s.atDepth (j+1) ≤ s.step+s.atDepth j := by
    unfold atDepth; rw [Nat.mul_succ]; omega
  unfold branch width
  refine ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),pow_dvd_pow _ up,?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) step

end Ladder
end GMP.Queries.Levels
