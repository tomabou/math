import FastLDMI.Polar.Twist

/-!
# Linear tests as transversality conditions

This representation makes it possible to replace one input of a
composition while keeping every other input fixed.
-/

open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {h : V} {r : V → K}

structure Opposite (h : V) (r : V → K) (R : Rep V K) : Prop where
  plane : Plane R
  criterion : ∀ x, On R x ↔ (∃ t : K, Y h x = t • r) ∧ r ⬝ᵥ X h x = 0

theorem opposite_exists (h : V) (r : V → K) (n : r ≠ 0) : ∃ R, Opposite h r R := by
  obtain ⟨P,p,y⟩ := ray_exists h n
  refine ⟨_,(turn_iso K univ).map p,fun x => ?_⟩
  rw [turn_on,y.on_iff p,turn_full_X,turn_full_Y]

theorem Opposite.test (g : Opposite h r R) (p : Plane P) (ev : Even P) :
    Tests P h r ↔ Apart P R := by
  constructor
  · intro t u x y
    obtain ⟨⟨c,d⟩,w⟩ := (g.criterion _).mp y
    obtain ⟨z,l,e,n⟩ := over p ev h
    have k : r ⬝ᵥ X h z ≠ 0 := fun j => n (t _ l e j)
    have m := on_polar p l x h
    rw [d,e,dotProduct_zero,add_zero,dotProduct_smul,dotProduct_comm,smul_eq_mul] at m
    rw [(mul_eq_zero.mp m).resolve_right k,zero_smul] at d
    exact t _ x d w
  · intro g' u x z w
    exact g' _ x ((g.criterion _).mpr ⟨⟨0,by rw [z,zero_smul]⟩,w⟩)

theorem Iso.apart {A : Change V K} (a : Iso A) (P R : Rep V K) :
    Apart (A*P) (A*R) ↔ Apart P R := by
  have i := mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr a.unit)
  constructor
  · intro g u x y
    exact i ((g _ (x.map _) (y.map _)).trans (mulVec_zero _).symm)
  · rintro g _ ⟨x,rfl⟩ ⟨y,e⟩
    rw [← mulVec_mulVec,← mulVec_mulVec] at e
    rw [← mulVec_mulVec,g (P *ᵥ x) ⟨x,rfl⟩ ⟨y,i e⟩,mulVec_zero]

theorem Iso.pull {A : Change V K} (a : Iso A) (P R : Rep V K) :
    Apart (A*P) R ↔ Apart P (A⁻¹*R) := by
  have h := a.apart P (A⁻¹*R)
  rwa [← Matrix.mul_assoc,mul_nonsing_inv _ a.unit,Matrix.one_mul] at h

theorem Apart.coord (p : Plane P) (J : Finset V) :
    Apart P (graph Jᶜ 0) ↔ Shows P J := by
  have g (u : H V → K) : On (graph Jᶜ 0) u ↔ top J u = 0 := by
    have e : bot Jᶜ u = top J u := by
      ext i
      by_cases p : i ∈ J <;> simp [bot,other,top,spot,p]
    rw [graph_on,e,zero_mulVec]
  constructor
  · intro e
    have inj := p.inj
    apply shows_iff.mpr
    intro x t
    exact inj ((e _ ⟨x,rfl⟩ ((g _).mpr t)).trans (mulVec_zero _).symm)
  · intro e u t w
    exact t.erase e ((g _).mp w)

end FastLDMI.Polar
