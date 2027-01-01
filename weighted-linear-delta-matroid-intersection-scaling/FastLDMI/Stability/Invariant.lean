import FastLDMI.Stability.Order

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}

variable {Q : Rep V K} {J : Finset V} {w t : ℤ} {q : V → ℤ}

theorem Keeps.same (w : Keeps N P) (e : Same P Q) : Keeps N Q :=
  fun u f => e.symm.of_on (w u (e.of_on f))

theorem Keeps.factor (k : Keeps N P) (e : Shows P J) :
    Polar.norm P J * upper J (N * Polar.norm P J) = N * Polar.norm P J := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let u := Polar.norm P J *ᵥ Pi.single i 1
  have f : On (Polar.norm P J) (N *ᵥ u) :=
    k.same (Same.norm e) u ⟨_,rfl⟩
  obtain ⟨y,z⟩ := f
  rw [← mulVec_mulVec,← top_mv,← mulVec_mulVec]
  change Polar.norm P J *ᵥ top J (N *ᵥ u) = N *ᵥ u
  rw [← z,top_mv,e.norm_upper,one_mulVec]

theorem Keeps.of_factor {A : Matrix V V K} (f : P * A = N * P) : Keeps N P := by
  rintro _ ⟨x,rfl⟩
  exact ⟨A *ᵥ x,by rw [mulVec_mulVec,f,mulVec_mulVec]⟩

theorem Keeps.leading (k : Keeps N P) (w₀ : Fits q t N)
    (p : Plane P) (e : Layer P q w Q) : Keeps (front q t N) Q := by
  obtain ⟨J,s⟩ := e.plane.chart
  obtain ⟨m,b⟩ := (e.test _).mp s
  have a : Peak P q J := ⟨m,by rw [b]; exact e.under⟩
  have f := a.filtered p
  let X := Polar.norm P J
  let c := fun i => scale q J i + t
  let d := fun i => price q i + t
  have h : Respects d c X := fun _ _ n => add_le_add_left (f n) _
  have u : Respects (scale q J) c (upper J (N*X)) :=
    (Respects.mul w₀ h).rows (spot J)
  have y : lead d c X = lead (price q) (scale q J) X := by
    ext i j
    simp only [lead_apply,d,c,add_left_inj]
  have l := f.lead_mul u
  rw [k.factor m,Respects.lead_mul w₀ h,y] at l
  have st : Same Q (lead (price q) (scale q J) X) := by
    have z := Same.norm s
    rw [e.at_eq m b] at z
    exact z
  exact (Keeps.of_factor (N := front q t N) l.symm).same st.symm

end
end FastLDMI.Stability
