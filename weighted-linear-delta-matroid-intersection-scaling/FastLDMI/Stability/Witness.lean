import FastLDMI.Forest.Join
import FastLDMI.Rebuild.Quotient

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}
  [Fintype I] [DecidableEq I] {g : V → I} {a : Heads g} {i j : I}

def Valid (a : Heads g) (P : Family g K) :=
  ∀ i, Plane (P i) ∧ ∃ v, Ray (a i) v (P i)

def Flat (R : Change V K) (h : V) (x : H V → K) := Y h (R *ᵥ x) = 0

def Witness (R : Change V K) (h : V) (a : Heads g) :=
  ∀ v, ¬ Flat R h v → ∃ P : Family g K, Valid a P ∧
    ∀ u, On (direct g P) u → Flat R h u → polar u v = 0 → u = 0

def Stays (R : Change V K) (h : V) (N : Change V K) :=
  ∀ x, Flat R h x → Flat R h (N *ᵥ x)

theorem inj (r : Iso R) : Function.Injective R.mulVec :=
  mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr r.unit)

theorem witness (r : Iso R)
    (find : ∀ t : V → K, t ≠ 0 → ∃ P : Family g K, Valid a P ∧
      Tests (R * direct g P) h t) : Witness R h a := by
  intro v n
  obtain ⟨P,w,t⟩ := find (Y h (R *ᵥ v)) n
  refine ⟨P,w,fun u d f p => inj r ?_⟩
  rw [mulVec_zero]
  apply t _ (d.map R) f
  rw [← r.polar,polar_eq (flat h)] at p
  change X h (R *ᵥ u) ⬝ᵥ Y h (R *ᵥ v) + X h (R *ᵥ v) ⬝ᵥ Y h (R *ᵥ u) = 0 at p
  rw [show Y h (R *ᵥ u) = 0 from f,dotProduct_zero,add_zero,dotProduct_comm] at p
  exact p

theorem meet (r : Iso R) (h : V) {P : Family g K} (p : Valid a P)
    (count : ∀ S : Rep V K, Plane S → Polar.Even S → Polar.Even (R * S)) :
    ∃ u, On (direct g P) u ∧ Flat R h u ∧ u ≠ 0 := by
  have pl := plane (P := P) (fun i => (p i).1)
  have ev := Bundle.even (P := P) (fun i => ray_even (p i).1 (p i).2.choose_spec)
  obtain ⟨_,⟨v,rfl⟩,z,n⟩ := over (r.map pl) (count _ pl ev) h
  rw [← mulVec_mulVec] at z n
  exact ⟨_,⟨v,rfl⟩,z,fun w => n (by rw [w,mulVec_zero])⟩

omit [DecidableEq V] in
theorem polar0 (x : H V → K) : polar x 0 = 0 := by simp [polar,energy]

theorem lone_test (g : V → I) (i : I) (x : H (Part g i) → K) (u : H V → K) :
    polar u (loneH g i x) = polar (atH g i u) x := by
  rw [polar_sum g,sum_eq_single i]
  · rw [atH_lone]
  · intro j _ n; rw [atH_lone_ne g n,polar0]
  · simp

theorem probe (r : Iso R) (h : V) (a : Heads g) (i : I) :
    ∃ x : H (Part g i) → K, ¬ Flat R h (loneH g i x) := by
  let w := Star.unitVec K (a i)
  let z := put (flat (a i)) w w
  have q : energy z = 1 := by
    rw [energy_eq (flat (a i)),top_put,bot_put]
    simp [w]
  refine ⟨z,fun d => zero_ne_one (α := K) ?_⟩
  have b := r.energy (loneH g i z)
  rw [energy_eq (flat h),show bot (flat h) _ = 0 from d,dotProduct_zero,
    energy_sum g,sum_eq_single i] at b
  · rwa [atH_lone,q] at b
  · intro j _ n; rw [atH_lone_ne g n]; simp [energy]
  · simp

end
end FastLDMI.Stability
