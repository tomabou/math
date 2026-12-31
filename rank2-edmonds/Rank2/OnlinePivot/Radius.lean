import Rank2.PivotLocal.Scale
import Rank2.OnlineBatch.Rows

/-! Compute the panel scale by a bounded integer bisection. The work
bound below only needs that the interval loses at least one element
per test. The tested power has a fixed exponent. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxHeartbeats 500000
namespace Rank2.OnlinePivot
open Online Online.Batch PivotLocal.Scale

def power (v : ℕ) : ℕ → Run ℕ
  | 0 => .step 1 8
  | i+1 =>
    let r := power v i
    .step (r.val*v) (r.work+12)

theorem power_eq (v i : ℕ) : power v i = .step (v^i) (8+12*i) := by
  induction i with
  | zero => simp [power]
  | succ i ih => simp [power,ih,Run.step,pow_succ,Nat.mul_succ,add_assoc]

def bisect (u : ℕ) : ℕ → ℕ → ℕ → Run ℕ
  | 0,l,_ => .step l 16
  | k+1,l,h =>
    if h ≤ l then .step l 24 else
      let t := (h+l)/2
      let e := power t 400
      let r := if u ≤ e.val then bisect u k l t else bisect u k (t+1) h
      .step r.val (e.work+r.work+48)

theorem test_root (m t : ℕ) : width m ≤ t^400 ↔ ⌈root m⌉₊ ≤ t := by
  constructor
  · intro h
    have hm := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ width m)
      (show (width m:ℝ) ≤ (t:ℝ)^400 by exact_mod_cast h) (by norm_num : (0:ℝ) ≤ 1/400)
    rw [← Real.rpow_natCast_mul (by positivity),
      show (↑(400:ℕ):ℝ)*(1/400) = 1 by norm_num,Real.rpow_one] at hm
    exact Nat.ceil_le.mpr hm
  intro h
  exact (roundUp m).trans (Nat.pow_le_pow_left h _)

theorem bisect_ok (m k l h : ℕ) (hl : l ≤ ⌈root m⌉₊) (hh : ⌈root m⌉₊ ≤ h)
    (hk : h ≤ l+k) :
    (bisect (width m) k l h).val = ⌈root m⌉₊ ∧
    (bisect (width m) k l h).work ≤ 24+5000*k ∧ (bisect (width m) k l h).peak=0 := by
  induction k generalizing l h with
  | zero =>
    simp only [bisect,Run.step,and_true]
    omega
  | succ k ih =>
    rw [bisect]
    split
    · simp only [Run.step,and_true]
      omega
    simp only [power_eq,Run.step,test_root]
    split
    · have hx := ih l ((h+l)/2) hl (by omega) (by omega)
      exact ⟨hx.1,by omega,trivial⟩
    · have hx := ih ((h+l)/2+1) h (by omega) hh (by omega)
      exact ⟨hx.1,by omega,trivial⟩

/-- The fixed overhead pays for stage counters and the bounded powers
of the chosen radius in the three calls and in the initial panel. -/
def measure (Q m : ℕ) : Run ℕ :=
  let r := bisect (width m) (width m) 0 (width m)
  .step (Q+2*r.val) (r.work+32768)

theorem measure_ok (Q m : ℕ) :
    (measure Q m).val = radius Q m ∧
    (measure Q m).work ≤ listCost 64 (width m) ∧ (measure Q m).peak=0 := by
  have h := bisect_ok m (width m) 0 (width m) (Nat.zero_le _)
    ((test_root _ _).mp (Nat.le_self_pow (by decide) _)) (by omega)
  have ht := Nat.mul_le_mul_right (width m+1) (show 2 ≤ limit (width m) by unfold limit;omega)
  simp only [measure,Run.step,h.1,radius,true_and,and_true,listCost,Nat.mul_assoc 512]
  omega

theorem limit_factor (E t : ℕ) : limit (E*t) ≤ limit t+E := by
  induction E with
  | zero => simpa using limit_mono (Nat.zero_le t)
  | succ E ih =>
    by_cases he : E=0
    · subst E; simp
    have h := limit_mono (Nat.mul_le_mul_right t (show E+1 ≤ E+E by omega))
    rw [Nat.add_mul E E t,← Nat.mul_two] at h
    have := limit_twice (E*t)
    omega

theorem limit_increment (t : ℕ) : limit (t+1) ≤ limit t + 1 := by
  by_cases ht : t=0
  · subst t;decide
  exact (limit_mono (show t+1 ≤ t*2 by omega)).trans (limit_twice _)

theorem step_width {Q d n p m r i : ℕ} (hr : r = radius Q m) (hi : i*7 ≤ 400) :
    limit (d+n+p+m+r^i+1) ≤ ((Q+4)^400+3)*limit (d+n+p+m) := by
  subst r
  let E := (Q+4)^400
  let t := d+n+p+m
  have he : radius Q m ^ i ≤ E*(t+1) := by
    refine (Nat.pow_le_pow_right (unit Q m) (show i ≤ 400 by omega)).trans
      ((bound Q m).trans (Nat.mul_le_mul_left _ ?_))
    unfold width
    dsimp [t]
    omega
  have h := limit_factor (E+1) (t+1)
  have hx : t + radius Q m^i + 1 ≤ (E+1)*(t+1) := by rw [Nat.succ_mul]; omega
  refine ((limit_mono hx).trans h).trans ?_
  have hu := limit_increment t
  have ht := Nat.mul_le_mul_left E (show 2 ≤ limit t by unfold limit;omega)
  change _ ≤ (E+3)*limit t
  rw [Nat.add_mul]
  have h₂ : 2 ≤ limit t := by unfold limit;omega
  omega

end Rank2.OnlinePivot
