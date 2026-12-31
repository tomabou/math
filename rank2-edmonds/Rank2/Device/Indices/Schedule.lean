import Rank2.Device.Indices.Base
import Rank2.OnlineSchedule.Dimensions
import Rank2.OnlinePivot.Radius
import Rank2.OnlineBatch.Root

/-!
The three integer scale computations and the recursive multiplication clock.
A bound on each possible trial covers the powers tested before convergence.
-/
set_option autoImplicit false
set_option exponentiation.threshold 10000
namespace Rank2.Device.Indices
open Online

variable {k n x i j t a b e m Q : ℕ}

theorem depth_bound (hk : 2 ≤ k) (n : ℕ) : OnlineFast.depth k n ≤ n.size := by
  rcases n.eq_zero_or_pos with h|h
  · subst n
    exact le_rfl
  rw [OnlineFast.depth_eq hk h]
  exact Nat.lt_size.mpr ((Nat.pow_le_pow_left hk _).trans (Nat.pow_log_le_self k h.ne'))

theorem clock_bound (hk : 2 ≤ k) (n : ℕ) :
    (UniformMM.clock k n).val ≤ n.size := by
  rw [show (UniformMM.clock k n).val = OnlineFast.depth k n from
    (OnlineFast.climb_spec k n n 1).1.symm]
  exact depth_bound hk _

/-- Every width in the polynomial multiplication tower is short, even
when the request is zero. -/
theorem radix (hk : 2 ≤ k) (hi : i ≤ OnlineFast.depth k n) :
    (OnlineFast.span k i).size ≤ k.size+(n.size+1) := by
  rcases n.eq_zero_or_pos with h|h
  · subst n
    have he : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [he,OnlineFast.span,Nat.size_one]
    omega
  have ht : OnlineFast.span k i ≤ OnlineFast.span k (OnlineFast.depth k n) := by
    rw [OnlineFast.span_pow,OnlineFast.span_pow]
    exact Nat.pow_le_pow_right (by omega) hi
  exact (Nat.size_le_size (ht.trans (OnlineFast.depth_bounds hk h).2)).trans
    ((mul_size _ _).trans (by omega))

theorem tensor (hk : 2 ≤ k) (hi : i ≤ (UniformMM.clock k n).val) (a : ℕ) :
    (a^i).size ≤ n.size*a.size+1 :=
  bounded_power le_rfl (hi.trans (clock_bound hk _))

theorem copies (hk : x ≤ n) (hi : i ≤ k) :
    (UniformMM.copies x 0 i).val.size ≤ n.size+k.size := by
  rw [UniformMM.copies_val,Nat.zero_add]
  exact (mul_size _ _).trans (Nat.add_le_add (Nat.size_le_size hk) (Nat.size_le_size hi))

/-- Both bisections start at [0,n] and keep a subinterval.
This is the bound including the addition before the division. -/
theorem step {l h : ℕ} (hl : l < h) (hh : h ≤ n) :
    (l+h).size ≤ n.size+1 ∧ l ≤ (l+h)/2 ∧ (l+h)/2+1 ≤ h :=
  ⟨finite_sum_size _ _ _ (Nat.size_le_size (hl.le.trans hh))
    (Nat.size_le_size hh),by omega,by omega⟩

theorem hundred {x i n : ℕ} (hx : x ≤ n) (hi : i ≤ 100) :
    (OnlineSchedule.multiply x i).val.size ≤ 100*n.size+1 := by
  rw [OnlineSchedule.multiplied]
  exact bounded_power hx hi

theorem panel {x i n : ℕ} (hx : x ≤ n) (hi : i ≤ 400) :
    (OnlinePivot.power x i).val.size ≤ 400*n.size+1 := by
  rw [OnlinePivot.power_eq]
  exact bounded_power hx hi

theorem descending (hx : x ≤ width m) (he : e ≤ 3200) :
    (x^e).size ≤ 3200*(m.size+1)+1 :=
  (bounded_power hx he).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (width_size _)) _)

theorem searched (u k l h : ℕ) (hl : l ≤ h) :
    (OnlineSchedule.search u k l h).val ≤ h := by
  induction k generalizing l h with
  | zero => exact hl
  | succ k ih =>
    rw [OnlineSchedule.search]
    split
    · dsimp only [Run.step]
      split
      · exact (ih _ _ (by omega)).trans (by omega)
      exact ih _ _ (by omega)
    exact hl

theorem phase {β x : ℝ} (v : OnlineSchedule.Pair β x) (m : ℕ) :
    let r := (OnlineSchedule.sizes v m).val
    r.1.size ≤ m.size+1 ∧ r.2.size ≤ m.size+1 :=
  ⟨(Nat.size_le_size (searched _ _ 0 _ (Nat.zero_le (width m)))).trans (width_size _),
    (Nat.size_le_size (searched _ _ 0 _ (Nat.zero_le (width m)))).trans (width_size _)⟩

/-- Widths of the large and intermediate scale parameters. The offsets
Q are fixed once for a chosen solver, independently of the instance. -/
theorem batch_scale (Q m : ℕ) :
    (Online.Batch.scale Q m).val.size ≤ max Q.size (m.size+1)+1 := by
  have hb : (Online.Batch.descendRoot (width m) (width m)).val ≤ width m := by
    rw [(Online.Batch.descendRoot_ok m _).1]
    exact min_le_left ..
  exact (add_size Q _).trans (Nat.add_le_add_right
    (max_le_max le_rfl ((Nat.size_le_size hb).trans (width_size m))) _)

theorem panel_scale (Q m : ℕ) :
    (OnlinePivot.measure Q m).val.size ≤ max Q.size (m.size+3)+1 := by
  rw [(OnlinePivot.measure_ok _ _).1]
  have h := (OnlinePivot.test_root m (width m)).mp (Nat.le_self_pow (by decide) _)
  have hh := (Nat.size_le_size h).trans (width_size m)
  have ht := mul_size 2 ⌈PivotLocal.Scale.root m⌉₊
  rw [show (2:ℕ).size=2 from rfl] at ht
  exact (add_size Q _).trans (Nat.add_le_add_right (max_le_max le_rfl
    (show (2*⌈PivotLocal.Scale.root m⌉₊).size ≤ m.size+3 by omega)) _)

end Rank2.Device.Indices
