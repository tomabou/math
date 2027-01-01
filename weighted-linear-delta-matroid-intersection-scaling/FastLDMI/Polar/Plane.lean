import FastLDMI.Polar.Coords

/-!
# Maximal totally singular planes and transversals

For the existence of a transversal, minimize the kernel of a coordinate
projection. A nonzero vector of a minimal kernel reveals a coordinate
whose mate can replace it. Polarization shows that this strictly shrinks
the kernel, including in characteristic two.
-/

open Matrix Finset
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {J D : Finset V} {x y : V → K}

structure Plane (P : Rep V K) : Prop where
  inj : Function.Injective P.mulVec
  flat : ∀ x, energy (P *ᵥ x) = 0

def Shows (P : Rep V K) (J : Finset V) := IsUnit (upper J P).det

theorem unit_iff {A : Matrix V V K} :
    IsUnit A.det ↔ ∀ x, A *ᵥ x = 0 → x = 0 := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun h x e => h (e.trans (mulVec_zero _).symm),fun h x y e => ?_⟩
  exact sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub,e,sub_self]))

theorem shows_iff : Shows P J ↔ ∀ x, top J (P *ᵥ x) = 0 → x = 0 :=
  unit_iff

theorem Shows.inject (h : Shows P J) : Function.Injective P.mulVec := by
  intro x y e
  exact sub_eq_zero.mp (shows_iff.mp h (x-y) (by rw [mulVec_sub,e,sub_self,top_zero]))

theorem Shows.rebase (P : Rep V K) (J : Finset V) {A : Matrix V V K}
    (u : IsUnit A.det) : Shows (P*A) J ↔ Shows P J := by
  rw [Shows,upper_mul,det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff,Shows,isUnit_iff_ne_zero,and_iff_left u.ne_zero]

namespace Plane
variable (p : Plane P)
include p

theorem polar (J : Finset V) (x y : V → K) :
    top J (P *ᵥ x) ⬝ᵥ bot J (P *ᵥ y) + top J (P *ᵥ y) ⬝ᵥ bot J (P *ᵥ x) = 0 := by
  have z (v : V → K) := (energy_eq J (P *ᵥ v)).symm.trans (p.flat v)
  simp only [top_mv,bot_mv] at z ⊢
  have h := z (x+y)
  rw [mulVec_add,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,z,z,zero_add,
    add_zero] at h
  exact h

theorem improve {i : V} (e : top J (P *ᵥ x) = 0) (nz : bot J (P *ᵥ x) i ≠ 0)
    (f : top (J ∆ {i}) (P *ᵥ y) = 0) : top J (P *ᵥ y) = 0 := by
  have z (j : V) (ne : j ≠ i) : top J (P *ᵥ y) j = 0 := by
    have g := congrFun f j
    rw [top_switch,if_neg (by simpa using ne)] at g
    exact g
  have h := p.polar J x y
  rw [e,zero_dotProduct,zero_add,dotProduct,sum_eq_single i] at h
  · ext j
    by_cases n : j = i
    · subst j; exact (mul_eq_zero.mp h).resolve_right nz
    · exact z j n
  · exact fun j _ g => by rw [z j g,zero_mul]
  · simp

theorem chart : ∃ J, Shows P J := by
  let F := fun J => {x : V → K | top J (P *ᵥ x) = 0}
  obtain ⟨J,_,minJ⟩ := exists_minimalFor F (univ : Finset (Finset V)) univ_nonempty
  refine ⟨J,shows_iff.mpr fun x e => ?_⟩
  have g : bot J (P *ᵥ x) = 0 := by
    ext i
    by_contra bad
    have b : F (J ∆ {i}) ≤ F J := fun _ q => p.improve e bad q
    have w : top (J ∆ {i}) (P *ᵥ x) = 0 := minJ (mem_univ _) b e
    apply bad
    simpa [top_switch] using congrFun w i
  have d : P *ᵥ x = 0 := parts J e g
  exact p.inj (d.trans (mulVec_zero _).symm)

end Plane
end FastLDMI.Polar
