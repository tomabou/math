import FastLDMI.Envelope.Logs

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # From dimension-dependent physical rates to a uniform real bound -/

structure Profile (u d r : ℕ) (A δ : ℝ) : Prop where
  positive : 0 < A
  nonneg : 0 ≤ δ
  le : (u:ℝ) ≤ A * (d:ℝ)^δ * (bits d:ℝ)^r

def prefactor (r : ℕ) (A δ ε : ℝ) :=
  A^2 * (logCost ((ε-2*δ) / (2*r+3:ℕ)))^(2*r+3)

def constant (r : ℕ) (A δ ε : ℝ) :=
  ((10^20+totalCost : ℕ):ℝ) * prefactor r A δ ε * 2 * ratio *
    (107776:ℝ)^(5/2+ε)

theorem prefactor_pos (r : ℕ) (a : 0 < A) (gap : 2*δ < ε) :
    0 < prefactor r A δ ε := by
  unfold prefactor
  have p := sub_pos.mpr gap
  have q := logCost_pos (show 0 < (ε-2*δ) / (2*r+3:ℕ) by positivity)
  positivity

theorem constant_pos (r : ℕ) (a : 0 < A) (gap : 2*δ < ε) :
    0 < constant r A δ ε := by
  have i := prefactor_pos r a gap
  have j := ratio_pos
  unfold constant
  positivity

theorem absorb (s : Profile u d r A δ) (p : 0 < d) (gap : 2*δ < ε) :
    (u:ℝ)^2 * (bits d:ℝ)^3 ≤ prefactor r A δ ε * (d:ℝ)^ε := by
  have h : 0 < (d:ℝ) := by positivity
  have t := power p (sub_pos.mpr gap) (show 0 < 2*r+3 by omega)
  calc
    _ ≤ (A*(d:ℝ)^δ*(bits d:ℝ)^r)^2 * (bits d:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.le 2) (by positivity)
    _ = A^2 * (d:ℝ)^(2*δ) * (bits d:ℝ)^(2*r+3) := by
      rw [show 2*δ=δ*(2:ℕ) by push_cast;ring,Real.rpow_mul_natCast h.le,pow_add,pow_mul]
      ring
    _ ≤ A^2 * (d:ℝ)^(2*δ) *
        ((logCost ((ε-2*δ)/(2*r+3:ℕ)))^(2*r+3) * (d:ℝ)^(ε-2*δ)) :=
      mul_le_mul_of_nonneg_left t (by positivity)
    _ = prefactor r A δ ε * (d:ℝ)^ε := by
      rw [Real.rpow_sub h]
      unfold prefactor
      have v : 0 < (d:ℝ)^(2*δ) := by positivity
      field_simp

theorem estimate (a : Rates d M f α b e q u) (s : Profile u d r A δ)
    (gap : 2*δ < ε) (W : ℕ) :
    (raw d M u W:ℝ) ≤ ((10^20+totalCost:ℕ):ℝ) * prefactor r A δ ε * 2 * ratio *
      (d:ℝ)^(5/2+ε) * Real.log (2+(W:ℝ)) := by
  have h := absorb s a.pos gap
  have v := prefactor_pos r s.positive gap
  have y := ratio_pos
  have pd : 0 < (d:ℝ) := Nat.cast_pos.mpr a.pos
  have j := root a.size
  have k := weight W
  let z : ℝ := ((10^20+totalCost:ℕ):ℝ)
  have z₀ : 0 ≤ z := by unfold z;positivity
  calc
    _ = z*((u:ℝ)^2 * (bits d:ℝ)^3) * (d:ℝ)^2 * M * bits (W+1) := by
      unfold raw z
      simp only [Nat.cast_mul,Nat.cast_pow]
      ring
    _ ≤ z*(prefactor r A δ ε * (d:ℝ)^ε) * (d:ℝ)^2 * (2*(d:ℝ)^(1/2:ℝ)) *
        (ratio * Real.log (2+(W:ℝ))) := by
      apply mul_le_mul _ k (by positivity) (by positivity)
      apply mul_le_mul _ j (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h z₀) (by positivity)
    _ = _ := by
      rw [show 5/2+ε=(2+(1/2:ℝ))+ε by ring, Real.rpow_add pd, Real.rpow_add pd,
        Real.rpow_two]
      unfold z
      ring

end
end FastLDMI.Envelope
