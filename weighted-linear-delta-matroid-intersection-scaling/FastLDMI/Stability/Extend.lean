import FastLDMI.Stability.Rise

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}

variable {q : V → ℤ} {t l : ℤ}

theorem high_arrow (w : Fits q t N) (h : V) (p : 0 < l) (a : Adj (front q t N)) :
    Arrow h (front (grow q h l) (t+2*l) N) := by
  refine ⟨high_X w h p,fun v b => ?_,?_⟩
  · apply pair_xy h _ _ (high_X w h p v)
    rw [high_Y w h p,b,show put (flat h) (0 : V → K) 0 = 0 from put_parts _ 0,mulVec_zero]
  · have d (u v : H V → K) :
        polar u (front (grow q h l) (t+2*l) N *ᵥ v) =
        polar (put (flat h) (X h u) 0) (front q t N *ᵥ put (flat h) (X h v) 0) := by
      have x := high_X w h p v
      have y := high_Y w h p v
      unfold X at x
      unfold Y at y
      rw [polar_eq (flat h),polar_eq (flat h),top_put,bot_put,
        x,zero_dotProduct,add_zero,y,dotProduct_zero,add_zero]
      rfl
    intro u v
    rw [d,d,a]

theorem high_ne (w : Fits q t N) (p : 0 < l) (r : Iso R)
    {M : Change V K} (e : front q t N = carry R M) (d : ¬ Stays R h M) :
    front (grow q h l) (t+2*l) N ≠ 0 := by
  intro z
  apply d
  intro u b
  have y := high_Y w h p (R *ᵥ u)
  have v : put (flat h) (X h (R *ᵥ u)) 0 = R *ᵥ u :=
    by rw [← show bot (flat h) (R *ᵥ u) = 0 from b]; exact put_parts ..
  rw [v,z,zero_mulVec,e,carry_mv,mulVec_mulVec _ R⁻¹ R,nonsing_inv_mul _ r.unit,one_mulVec] at y
  exact y.symm

theorem rise_step (w : Fits q t N) (p : 0 < l) (r : Preserves q q R)
    (c : Adj (front q t N)) (d : ¬ Stays (cutOp q R) h (front q t N)) :
    Fits (grow q h l) (t+2*l) (carry R N) ∧
    Arrow h (front (grow q h l) (t+2*l) (carry R N)) ∧
    front (grow q h l) (t+2*l) (carry R N) ≠ 0 := by
  have a := w.transport r
  exact ⟨a.grow _ p,high_arrow a _ p (by rw [w.leading r]; exact c.transport r.leading.toIso),
    high_ne a p r.leading.toIso (w.leading r) d⟩

end
end FastLDMI.Stability
