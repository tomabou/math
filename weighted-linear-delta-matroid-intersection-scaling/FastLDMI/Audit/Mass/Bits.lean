import FastLDMI.Audit.Mass.Chain

/-! # An input-only bit bound conditional on the public time inequality -/

namespace FastLDMI.Audit.Mass
open History Scaling
noncomputable section

def growthBits (d W T : ℕ) :=
  3*T + bits (perDigit d)*History.count d W + bits (feeCap d W+1)

def width (d W T : ℕ) := overheadBits d W + growthBits d W T

theorem magnitude (d W T : ℕ) :
    maximumRun d W T < 2^growthBits d W T := by
  unfold growthBits maximumRun
  rw [pow_add,pow_add,pow_mul,pow_mul,show (2:ℕ)^3 = 8 by decide]
  have a := Nat.pow_le_pow_left (bits_cover (perDigit d)).le (History.count d W)
  have b := Nat.mul_le_mul_left (8^T) a
  exact Nat.mul_lt_mul_of_le_of_lt b (bits_cover (feeCap d W+1)) (by positivity)

theorem range {D d W T : ℕ} (e : D+1 ≤ maximumRun d W T) :
    diameter d W D < 2^width d W T := by
  have u := e.trans_lt (magnitude d W T)
  have s : bits (D+1) ≤ growthBits d W T := by
    by_contra! g
    exact Nat.not_le_of_gt u ((bits_test (Nat.succ_pos D) _).mpr g)
  exact (digits d W D).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left s _))

theorem affine (d W T : ℕ) : width d W T = width d W 0 + 3*T := by
  unfold width growthBits
  omega


end
end FastLDMI.Audit.Mass
