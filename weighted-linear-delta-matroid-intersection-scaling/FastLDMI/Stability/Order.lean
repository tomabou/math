import FastLDMI.Stability.Join

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}

variable {q q' : V → ℤ} {t b l : ℤ} {M : Change V K}

def Fits (q : V → ℤ) (t : ℤ) (N : Change V K) :=
  Respects (price q) (fun i => price q i + t) N

def front (q : V → ℤ) (t : ℤ) (N : Change V K) :=
  lead (price q) (fun i => price q i + t) N

def carry (R N : Change V K) := R*N*R⁻¹

theorem Fits.mono (w : Fits q t N) (e : t ≤ b) : Fits q b N := by
  intro i j n
  exact (w n).trans (add_le_add_right e _)

theorem Fits.drop (w : Fits q t N) (e : t < b) : front q b N = 0 := by
  ext i j
  by_contra z
  have k := lead_weight z
  have v : N i j ≠ 0 := by
    intro d; apply z; simp [front,lead_apply,d]
  have y : price q i ≤ price q j + t := w v
  change price q i = price q j + b at k
  omega

theorem Fits.transport (w : Fits q t N) (p : Preserves q' q R) :
    Fits q' t (carry R N) := by
  refine (p.filtered.mul w).mul ?_
  intro i j n
  exact add_le_add_left (p.inv.filtered n) _

theorem Fits.leading (w : Fits q t N) (p : Preserves q' q R) :
    front q' t (carry R N) = carry (lead (price q') (price q) R) (front q t N) := by
  have b : Respects (fun i => price q i + t) (fun i => price q' i + t) R⁻¹ :=
    fun _ _ n => add_le_add_left (p.inv.filtered n) _
  have d : lead (fun i => price q i + t) (fun i => price q' i + t) R⁻¹ =
      lead (price q) (price q') R⁻¹ := by
    ext i j
    simp only [lead_apply,add_left_inj]
  unfold front carry
  rw [(p.filtered.mul w).lead_mul b,p.filtered.lead_mul w,d,
    p.filtered.lead_inv (by rw [price_sum,price_sum]) p.unit]

theorem carry_mv (R N : Change V K) (u : H V → K) :
    carry R N *ᵥ u = R *ᵥ N *ᵥ R⁻¹ *ᵥ u := by
  rw [carry,← mulVec_mulVec,← mulVec_mulVec]

theorem Adj.transport (w : Adj N) (p : Iso R) : Adj (carry R N) := by
  have d (x y : H V → K) : polar x (carry R N *ᵥ y) =
      polar (R⁻¹ *ᵥ x) (N *ᵥ R⁻¹ *ᵥ y) := by
    have e := p.polar (R⁻¹ *ᵥ x) (N *ᵥ R⁻¹ *ᵥ y)
    rw [mulVec_mulVec,mul_nonsing_inv R p.unit,one_mulVec] at e
    rw [carry_mv]; exact e
  intro x y
  rw [d,d,w]

theorem carry_carry (R M N : Change V K) : carry (R*M) N = carry R (carry M N) := by
  simp only [carry,Matrix.mul_inv_rev,Matrix.mul_assoc]

theorem Fits.transport_dist (w : Fits q t N) (e : Respects (price q') (fun i => price q i + b) R)
    (f : Respects (price q) (fun i => price q' i + l) R⁻¹) : Fits q' (t + b + l) (carry R N) := by
  have k : Respects (price q') (fun i => price q i + (t+b)) (R*N) := by
    apply e.mul
    intro i j n
    have a : price q i ≤ price q j + t := w n
    change price q i + b ≤ price q j + (t+b)
    omega
  apply k.mul
  intro i j n
  have a : price q i ≤ price q' j + l := f n
  change price q i + (t+b) ≤ price q' j + (t+b+l)
  omega

end
end FastLDMI.Stability
