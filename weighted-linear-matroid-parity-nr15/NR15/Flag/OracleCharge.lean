import NR15.Flag.OracleSlots

/-! A full maximum can be afforded with a cost proportional to the
number of live rows plus the square root of the ambient dimension.
The one-stage call only charges the actual gain plus a constant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Rack NR53.Ordinary NR53.Ordinary.Route
open NR53.Packing
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {m N b : ℕ} {c : Command F}

def amount (δ : ℝ) (m N b : ℕ) := 6000*b*(m:ℝ)*multiplier δ m N

theorem step_bound (d : 0 < δ) (p : 0 < (rack c).r)
    (a : (rack c).r ≤ m) (s : spanSize (rack c).baseInput ≤ N)
    (u : gain c ≤ b) (k : 1 ≤ b)
    (r : c.2.2.2.2.2 = true → (rack c).r ≤ (10*b)^2) :
    steps δ c ≤ amount δ m N b := by
  let x := (rack c).baseInput
  let L := width c.2.2.2.2.2 (rack c)
  let V := oneRate (2+δ) x
  let P := multiplier δ m N
  have q : (logFactor x.rows:ℝ) * V ≤ 25*x.rows*P := quota d.le p a s
  have v : 0 ≤ V := zero_le_one.trans ((fast_charge F d).one p)
  have f : 0 ≤ P := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) d.le N)
  have y : 1 ≤ (x.rows:ℝ) := Nat.one_le_cast.mpr p
  have l : V ≤ 25*x.rows*P :=
    (le_mul_of_one_le_left v (Nat.one_le_cast.mpr (logFactor_pos _))).trans q
  have w : (L:ℝ)/Real.sqrt x.rows ≤ 10*b := by
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans_le y))).mpr
    unfold L width
    split
    next j =>
      have t : Real.sqrt x.rows ≤ 10*b := by
        apply (Real.sqrt_le_iff).2
        exact ⟨by positivity,by exact_mod_cast (show x.rows ≤ (10*b)^2 from r j)⟩
      change (x.rows:ℝ) ≤ _
      exact (Real.mul_self_sqrt (show 0 ≤ (x.rows:ℝ) by positivity)).symm.trans_le
        (mul_le_mul_of_nonneg_right t (by positivity))
    next =>
      have h := Real.sqrt_le_sqrt y
      rw [Real.sqrt_one] at h
      have t := mul_le_mul (show (1:ℝ) ≤ 10*b from by exact_mod_cast (show 1 ≤ 10*b by omega)) h
        (by norm_num) (by positivity)
      simpa using t
  have hu : (gain c:ℝ) ≤ b := Nat.cast_le.mpr u
  have hr : (x.rows:ℝ) ≤ m := Nat.cast_le.mpr a
  have hb : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr k
  calc
    steps δ c = (4+2*(gain c:ℝ))*V +
        12*((L:ℝ)/Real.sqrt x.rows)*(logFactor x.rows*V) := by
      change (4+2*(gain c:ℝ)+12*(L:ℝ)*logFactor x.rows/Real.sqrt x.rows)*V = _
      ring
    _ ≤ (4+2*(b:ℝ))*(25*m*P) + 12*(10*(b:ℝ))*(25*m*P) := by
      have w' : V ≤ 25*m*P := l.trans (by gcongr)
      have q' : (logFactor x.rows:ℝ)*V ≤ 25*m*P := q.trans (by gcongr)
      gcongr
    _ ≤ amount δ m N b := by
      have z := mul_le_mul_of_nonneg_right hb (show 0 ≤ m*P by positivity)
      change _ ≤ 6000*b*(m:ℝ)*P
      nlinarith only [z,show 0 ≤ b*(m*P) by positivity]

end NR15.Flag.Oracle

