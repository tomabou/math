import FastLDMI.Frontier.Parity

/-!
# Pulling a trial back through a pending record

Only the block on equal prices enters this computation. No ray
assumption on the lower leading plane is needed.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}

theorem coordinates (a : V) (x : H V → K) :
    pos (turn K {a} *ᵥ x) = X a x ∧ mom (turn K {a} *ᵥ x) = Y a x := by
  rw [turn_mv]
  constructor <;> ext i <;> by_cases h : i = a <;>
    simp [pos,mom,X,Y,top,bot,spot,other,changeAt,flat,h]

theorem reverse (a : V) (x : H V → K) :
    X a (turn K {a} *ᵥ x) = pos x ∧ Y a (turn K {a} *ᵥ x) = mom x := by
  have g := coordinates a (turn K {a} *ᵥ x)
  rw [mulVec_mulVec,turn_twice,one_mulVec] at g
  exact ⟨g.1.symm,g.2.symm⟩

def route (a b : V) (L : Matrix V V K) :=
  turn K {b} * basis L * turn K {a}

theorem route_X (a b : V) (L : Matrix V V K) (x : H V → K) :
    X b (route a b L *ᵥ x) = L *ᵥ X a x := by
  rw [route,← mulVec_mulVec,← mulVec_mulVec,(reverse ..).1,basis_mv,
    (coordinates ..).1]
  rfl

theorem route_Y (a b : V) (L : Matrix V V K) (x : H V → K) :
    Y b (route a b L *ᵥ x) = (L⁻¹)ᵀ *ᵥ Y a x := by
  rw [route,← mulVec_mulVec,← mulVec_mulVec,(reverse ..).2,basis_mv,
    (coordinates ..).2]
  rfl

theorem route_test (e : IsUnit L.det) (a b : V) (P : Rep V K) (r : V → K) :
    Tests (route a b L * P) b r ↔ Tests P a (r ᵥ* L) := by
  constructor
  · intro w x hx y s
    have h : Iso (route a b L) :=
      ((turn_iso ..).mul (basis_iso e)).mul (turn_iso ..)
    apply (unit_iff.mp h.unit) x
    apply w _ (hx.map _)
    · rw [route_Y,y,mulVec_zero]
    · rw [route_X,dotProduct_mulVec,s]
  · rintro w _ ⟨x,rfl⟩
    rw [← mulVec_mulVec,route_Y,route_X,dotProduct_mulVec]
    intro hy hs
    have q : IsUnit (L⁻¹)ᵀ.det := by rw [det_transpose]; exact isUnit_nonsing_inv_det _ e
    rw [w _ ⟨x,rfl⟩ ((unit_iff.mp q) _ hy) hs,mulVec_zero]

end
end FastLDMI.Polar.Frontier
