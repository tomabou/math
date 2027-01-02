import NR53.MassSchedule

/-! Charge a full grid at most once per window of bulk instructions, and charge only the stamped lists for the remaining scalar work. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable {v' p' : Mem ℕ} {Q S' : Tape F} {q' : Command F} {a d f : ℕ}
open Windows.Pending (Action Hierarchy Schedule Legal Room stamps clock bulk mode fst snd adds unit common_schedule)
open Alarm.Pilot (fetch message tape_time)
open Windows.Pending (charge work one_scale coarse total last_le)
variable {δ : ℝ}

def portions (m s t : ℕ) := min (s+t/s) (s+m/s+s*t/m+1)

def meterVolume (m n s t : ℕ) := portions m s t * (m*n)

theorem portions_mono (m s : ℕ) (a : k ≤ t) :
    portions m s k ≤ portions m s t :=
  min_le_min (Nat.add_le_add_left (Nat.div_le_div_right a) _)
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ a)) _) _)

theorem portions_board (m s t : ℕ) : s ≤ portions m s t := by
  exact le_min (Nat.le_add_right _ _) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

theorem portions_time (t : ℕ) (x : 0 < s) (y : s*s ≤ m) : s*t ≤ portions m s t*m := by
  suffices s*t ≤ (s+t/s)*m ∧ s*t ≤ (s+m/s+s*t/m+1)*m by
    unfold portions;rcases le_total (s+t/s) (s+m/s+s*t/m+1) with h|h
    · rw [min_eq_left h];exact this.1
    rw [min_eq_right h];exact this.2
  constructor
  · calc
      _ ≤ s*(s*(t/s+1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ x).le
      _ = (t/s+1)*(s*s) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) y
  have p := (Nat.mul_pos x x).trans_le y
  rw [Nat.mul_comm _ m]
  exact (Nat.lt_mul_div_succ _ p).le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_add_left _ _)))

theorem scalar_meter (x : 0 < s) (y : s*s ≤ m) (a : l ≤ 8*t*n) :
    s*l ≤ 8*meterVolume m n s t := by
  refine (Nat.mul_le_mul_left s a).trans ?_
  rw [show s*(8*t*n) = 8*(s*t)*n by ring]
  exact (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 8 (portions_time t x y))).trans_eq
    (by unfold meterVolume;ring)

theorem meter_flow (x : 0 < s) (y : s*s ≤ m) (a : l ≤ 8*t*n)
    (b : k ≤ min t m/s) (r : Windows.Pending.work m n i j ≤ l+6*(m*n)) :
    charge m n s k i j ≤ 43*meterVolume m n s t := by
  have u : (k+1)*m*n ≤ meterVolume m n s t := by
    have p := b.trans (Nat.div_le_div_right (min_le_left _ _))
    have q := b.trans (Nat.div_le_div_right (min_le_right _ _))
    rw [Nat.mul_assoc,meterVolume,portions]
    exact Nat.mul_le_mul_right _ (le_min (by omega)
      ((Nat.succ_le_succ q).trans (Nat.succ_le_succ (Nat.le_add_right_of_le (Nat.le_add_left _ _)))))
  have v : s*(m*n) ≤ meterVolume m n s t := Nat.mul_le_mul_right _ (portions_board ..)
  have w := Nat.mul_le_mul_left (3*s) r
  rw [show 3*s*(l+6*(m*n)) = 3*(s*l)+18*(s*(m*n)) by ring] at w
  have z := scalar_meter x y a
  unfold charge;omega

def meterFee (δ : ℝ) (m n s t : ℕ) :=
  180 * Windows.Pending.scale δ s * (meterVolume m n s t:ℝ)

theorem meter_total (d : 0 ≤ δ) (x : 0 < s) (y : s*s ≤ m) (a : l ≤ 8*t*n)
    (b : k ≤ min t m/s) (r : Windows.Pending.work m n i j ≤ l+6*(m*n)) :
    (l:ℝ) + total δ m n s (2*1) k i j ≤ meterFee δ m n s t := by
  have h := one_scale d x
  have z := le_trans (Nat.le_mul_of_pos_left _ x) (scalar_meter x y a)
  have q : (l:ℝ) ≤ 8*(meterVolume m n s t:ℝ) := by exact_mod_cast z
  have g : (charge m n s k i j:ℝ) ≤ 43*(meterVolume m n s t:ℝ) := by exact_mod_cast meter_flow x y a b r
  have f := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (meterVolume m n s t) (α:=ℝ))
  have c := mul_le_mul_of_nonneg_left g (show 0 ≤ Windows.Pending.scale δ s by linarith)
  have v := coarse d x m n (2*1) k i j
  norm_num at v
  unfold meterFee
  linarith only [c,f,v,q]

/-! Derive the execution bound from the actual number of operations, independently of the original clock range. -/
theorem metered_plan (h : 0 ≤ δ) (x : Room m n s) (e : m ≤ n) (u : l ≤ 8*t*n)
    (a : localCount Q l true ≤ 2*m) (b : localCount Q l false ≤ 2*n) (d : bulks Q l ≤ m)
    (y : ∀ i < l, time (Q i) ≤ t) :
    plan δ (fetch F) (replay m n s l (metered Q) B) 1 ≤ meterFee δ m n s t := by
  rw [plan,tape_time]
  have v : prior (fetch F) (replay m n s l (metered Q) B) l ≤ min t m/s := by
    rw [prior,fetch_actions]
    exact last_le (fun _ => metered_until Q y d)
  exact meter_total h x.pos x.rows u v (effort_le (Q:=metered Q) e a b d)

end NR53.Held.Online.Flex.Mass
