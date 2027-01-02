import NR15.Boot.First

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

open NR53 NR15.Digit NR15.Flag NR15.Tier.Study Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {k n h j : ℕ} {σ δ : ℝ}

theorem sizes (t : Stage F) : 200 * big t ≤ 320000*t.x.pairs*t.x.rows ∧
    Late.major t.rows ≤ 3600*t.x.rows^2 := by
  obtain ⟨g,_,q,_,s,_⟩ := t.bounds
  have h := Nat.le_mul_of_pos_right t.x.pairs t.pos
  have b := Nat.mul_le_mul q q
  have e := Nat.mul_le_mul_right t.x.rows g
  unfold big Late.major
  constructor <;> nlinarith only [s,b,e,h,Nat.zero_le (t.x.pairs*t.x.rows)]

theorem size_log (t : Stage F) : logFactor (200*big t + Late.major t.rows) ≤
    1600004 * t.limit 1 := by
  obtain ⟨f,p⟩ := sizes t
  have y : 200*big t + Late.major t.rows ≤ 400000*(t.x.pairs+t.x.rows)^2 := by
    nlinarith only [f,p,Nat.zero_le (t.x.pairs*t.x.rows),Nat.zero_le (t.x.rows^2),Nat.zero_le (t.x.pairs^2)]
  have e := NR53.Launch.log_square (d:=(t.x.pairs+t.x.rows)^2) (N:=t.x.pairs+t.x.rows)
    (by nlinarith [Nat.zero_le (t.x.pairs+t.x.rows)])
  unfold Stage.limit lag
  rw [pow_one]
  exact (logFactor_scale y).trans ((Nat.mul_le_mul_left 400001 e).trans (by rw [← mul_assoc];exact le_rfl))

def coeff := 3600^3 * 320000 * 1600004^7

theorem guard (t : Stage F) : rate 3 7 (Late.major t.rows) (200*big t) ≤
    (coeff:ℝ)*t.bill 7 7 := by
  have q := Nat.mul_le_mul (Nat.pow_le_pow_left (sizes t).2 3) (sizes t).1
  have h := Nat.mul_le_mul q (Nat.pow_le_pow_left (size_log t) 7)
  unfold Stage.limit lag at h
  rw [pow_one] at h
  have e : (3600*t.x.rows^2)^3*(320000*t.x.pairs*t.x.rows) *
      (1600004*logFactor (t.x.pairs+t.x.rows))^7 =
      coeff*(t.x.rows^7*t.x.pairs*logFactor (t.x.pairs+t.x.rows)^7) := by
    unfold coeff
    ring
  rw [e] at h
  unfold Stage.bill rate
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=3), ← Nat.cast_ofNat (R:=ℝ) (n:=7)]
  rw [Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h


end NR15.Boot
