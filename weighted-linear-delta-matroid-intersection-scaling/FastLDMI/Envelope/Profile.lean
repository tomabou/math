import FastLDMI.Envelope.Analytic

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # Calculus for dimension-dependent factors in the physical clock -/

namespace Profile
variable {l v : ℕ} {B γ : ℝ}

theorem mono (p : Profile u d r A δ) (a : v ≤ u) : Profile v d r A δ :=
  ⟨p.positive,p.nonneg,(Nat.cast_le.mpr a).trans p.le⟩

theorem grow (p : Profile u d r A δ) (h : 0 < d) (a : r ≤ l) (b : δ ≤ γ) :
    Profile u d l A γ := by
  have c := p.positive
  have i : (1:ℝ) ≤ d := by exact_mod_cast h
  have j : (1:ℝ) ≤ bits d := by exact_mod_cast bits_pos d
  refine ⟨c,p.nonneg.trans b,p.le.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le i b) c.le)
    (pow_le_pow_right₀ j a) (by positivity) (by positivity)

theorem times (p : Profile u d r A δ) (q : Profile v d l B γ) (h : 0 < d) :
    Profile (u*v) d (r+l) (A*B) (δ+γ) := by
  have c := p.positive
  refine ⟨mul_pos c q.positive,add_nonneg p.nonneg q.nonneg,?_⟩
  rw [Nat.cast_mul]
  apply (mul_le_mul p.le q.le (by positivity) (by positivity)).trans
  rw [Real.rpow_add (by positivity),pow_add]
  exact le_of_eq (by ring)

theorem plus (p : Profile u d r A δ) (q : Profile v d l B γ) (h : 0 < d) :
    Profile (u+v) d (max r l) (A+B) (max δ γ) := by
  refine ⟨add_pos p.positive q.positive,p.nonneg.trans (le_max_left ..),?_⟩
  rw [Nat.cast_add,add_mul,add_mul]
  exact add_le_add (p.grow h (le_max_left ..) (le_max_left ..)).le
    (q.grow h (le_max_right ..) (le_max_right ..)).le

theorem power (p : Profile u d r A δ) (l : ℕ) :
    Profile (u^l) d (r*l) (A^l) (δ*l) := by
  refine ⟨pow_pos p.positive _,mul_nonneg p.nonneg (by positivity),?_⟩
  rw [Nat.cast_pow,Real.rpow_mul_natCast (by positivity),pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) p.le _

theorem fixed (u d : ℕ) : Profile u d 0 (u+1:ℝ) 0 := by
  refine ⟨by positivity,le_rfl,?_⟩
  simp

theorem bit (d : ℕ) : Profile (bits d) d 1 1 0 := by
  exact ⟨one_pos,le_rfl,by simp⟩

theorem ceil (p : 0 < d) (c : 0 ≤ A) (a : 0 ≤ δ) :
    Profile ⌈A*(d:ℝ)^δ⌉₊ d 0 (A+1) δ := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ A * (d:ℝ)^δ by positivity)
  refine ⟨by positivity,a,h.le.trans ?_⟩
  rw [pow_zero,mul_one,add_mul,one_mul]
  exact add_le_add le_rfl (Real.one_le_rpow (by exact_mod_cast p) a)

theorem roof {D ρ : ℕ} (a : 0 < D) (b : ρ^D ≤ 2^D*d) :
    Profile ρ d 0 2 (1/(D:ℝ)) := by
  have b₁ : (ρ:ℝ)^D ≤ (2:ℝ)^D * d := by exact_mod_cast b
  have t := Real.rpow_le_rpow (by positivity) b₁ (show 0 ≤ 1/(D:ℝ) by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_one_div_cancel (by positivity),Real.rpow_one,Real.rpow_one] at t
  exact ⟨by norm_num,by positivity,by simpa only [pow_zero,mul_one] using t⟩

end Profile

end
end FastLDMI.Envelope
