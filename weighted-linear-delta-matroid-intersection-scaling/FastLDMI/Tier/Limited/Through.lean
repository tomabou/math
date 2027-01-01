import FastLDMI.Tier.Limited.Shear
import FastLDMI.Arbor.Fusion
import FastLDMI.Rebuild.Partial

/-! # Removing off-window entries preserves both endpoint isometries -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {i j h k : V} {q s r : V → ℤ} {f g : V → K} {M L : Matrix V V K}
  {l : ℤ} {A : Change V K}


def correction (q : V → ℤ) (k : V) (l : ℤ) (f : V → K) :=
  trimFan q k l f - f + Star.unitVec K k

omit [Fintype V] in
theorem correction_ready (q : V → ℤ) (k : V) (l : ℤ) (f : V → K) :
    Ready (grow q k l) k (correction q k l f) := by
  refine ⟨by simp [correction,trimFan],fun j n => ?_⟩
  by_cases a : j = k
  · subst j; exact le_rfl
  have e : q k + 2*l < q j := by
    by_contra! w
    exact n (by simp [correction,trimFan,w,Star.delta,a,Ne.symm a])
  rw [grow,grow,if_pos rfl,if_neg a]
  omega

theorem trim_factor (q : V → ℤ) (k : V) (l : ℤ) (f : V → K) :
    fan k (trimFan q k l f) = fan k (correction q k l f) * fan k f := by
  rw [fan_compose (correction_ready ..).unit,combine,correction,add_sub_cancel_right,
    sub_add_cancel]

theorem ModAlong.trim (w : 0 ≤ l) (p : ModAlong q k s h l (Polar.basis (fan k f) * A)) :
    ModAlong q k s h l (Polar.basis (fan k (trimFan q k l f)) * A) := by
  obtain ⟨Z,a,x⟩ := p
  have b := (correction_ready q k l f).compatible
  have c := ((correction_ready q k l f).down w).compatible
  have y : Along q k s h l (Polar.basis (fan k (correction q k l f)) *
      (slide Z * (Polar.basis (fan k f) * A))) := ⟨c.preserves.mul x.base,b.preserves.mul x.high⟩
  rw [← Matrix.mul_assoc,basis_slide c.unit,Matrix.mul_assoc] at y
  rw [trim_factor,← basis_mul,Matrix.mul_assoc]
  refine ⟨_,Star.alt_of_quad ?_,y⟩
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

end
end FastLDMI.Polar
