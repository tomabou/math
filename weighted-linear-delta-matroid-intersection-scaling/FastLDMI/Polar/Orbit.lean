import FastLDMI.Polar.Peak

/-!
# Matrices representing the same plane

A change of basis on the right does not alter the normalized graph.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R S : Rep V K} {J : Finset V} {q : V → ℤ} {u : H V → K}

def Same (P R : Rep V K) := ∃ B : Matrix V V K, IsUnit B.det ∧ P * B = R
def On (P : Rep V K) (u : H V → K) := ∃ x, P *ᵥ x = u

namespace Same

@[refl] theorem refl (P : Rep V K) : Same P P := ⟨1,by simp,Matrix.mul_one _⟩

@[symm] theorem symm (h : Same P R) : Same R P := by
  obtain ⟨B,g,rfl⟩ := h
  exact ⟨B⁻¹,isUnit_nonsing_inv_det _ g,by rw [Matrix.mul_assoc,mul_nonsing_inv _ g,Matrix.mul_one]⟩

theorem trans (h : Same P R) (k : Same R S) : Same P S := by
  obtain ⟨A,g,rfl⟩ := h
  obtain ⟨B,t,rfl⟩ := k
  exact ⟨A*B,by rw [det_mul]; exact g.mul t,(Matrix.mul_assoc ..).symm⟩

theorem map (h : Same P R) (A : Change V K) : Same (A*P) (A*R) := by
  obtain ⟨B,t,rfl⟩ := h
  exact ⟨B,t,Matrix.mul_assoc ..⟩

theorem of_on (h : Same P R) (k : On R u) : On P u := by
  obtain ⟨B,_,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨B *ᵥ v,mulVec_mulVec ..⟩

theorem on_iff (h : Same P R) (u : H V → K) : On P u ↔ On R u :=
  ⟨h.symm.of_on,h.of_on⟩

theorem test (h : Same P R) (J : Finset V) : Shows P J ↔ Shows R J := by
  obtain ⟨B,g,rfl⟩ := h
  exact (Shows.rebase P J g).symm

theorem plane (h : Same P R) (p : Plane P) : Plane R := by
  obtain ⟨J,j⟩ := p.chart
  refine ⟨((h.test J).mp j).inject,fun x => ?_⟩
  obtain ⟨y,e⟩ := h.of_on (show On R _ from ⟨x,rfl⟩)
  rw [← e,p.flat]

theorem peak (h : Same P R) (p : Peak P q J) : Peak R q J :=
  ⟨(h.test _).mp p.showAt,fun i g => p.bound _ ((h.test _).mpr g)⟩

theorem norm_eq (h : Same P R) (j : Shows P J) : norm P J = norm R J := by
  have k := (h.test _).mp j
  obtain ⟨B,g,rfl⟩ := h
  calc
    _ = norm P J * (upper J (P*B) * (upper J (P*B))⁻¹) := by
      rw [mul_nonsing_inv _ k,Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc,upper_mul,← Matrix.mul_assoc,j.norm_cancel]
      rfl

theorem norm (h : Shows P J) : Same P (Polar.norm P J) :=
  ⟨_,isUnit_nonsing_inv_det _ h,rfl⟩

theorem of_norm_eq (h : Shows P J) (k : Shows R J) (e : Polar.norm P J = Polar.norm R J) :
    Same P R := by
  have n := Same.norm h
  rw [e] at n
  exact n.trans (Same.norm k).symm

theorem eq_of_on (p : Plane P) (r : Plane R) (h : ∀ u, On P u → On R u) :
    Same R P := by
  choose v g using fun j => h _ (show On P _ from ⟨Pi.single j 1,rfl⟩)
  let B : Matrix V V K := Matrix.of fun i j => v j i
  have m : R * B = P := by
    ext i j
    have t := congrFun (g j) i
    rw [mulVec_single_one] at t
    exact t
  refine ⟨B,?_,m⟩
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  apply p.inj
  rw [← m,← mulVec_mulVec,← mulVec_mulVec,e]

end Same
end
end FastLDMI.Polar
