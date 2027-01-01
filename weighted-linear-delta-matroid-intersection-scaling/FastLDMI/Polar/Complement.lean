import FastLDMI.Polar.Edge

/-!
# Complementary planes and polarization

Transverse n-planes in 2n dimensions give a unique decomposition.
-/
open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R S : Rep V K} {u v : H V → K} {J : Finset V}

def Apart (P R : Rep V K) := ∀ u, On P u → On R u → u = 0

def polar (u v : H V → K) := energy (u+v) - energy u - energy v

theorem polar_eq (J : Finset V) (u v : H V → K) :
    polar u v = top J u ⬝ᵥ bot J v + top J v ⬝ᵥ bot J u := by
  unfold polar
  rw [energy_eq J,energy_eq J,energy_eq J,top_add,bot_add,add_dotProduct,
    dotProduct_add,dotProduct_add]
  ring

omit [DecidableEq V] in
theorem On.add (x : On P u) (y : On P v) : On P (u+v) := by
  obtain ⟨a,rfl⟩ := x
  obtain ⟨b,rfl⟩ := y
  exact ⟨a+b,mulVec_add ..⟩

omit [DecidableEq V] in
theorem On.zero (P : Rep V K) : On P 0 := ⟨0,mulVec_zero _⟩

omit [DecidableEq V] in
theorem On.neg (x : On P u) : On P (-u) := by
  obtain ⟨a,rfl⟩ := x
  exact ⟨-a,mulVec_neg ..⟩

omit [DecidableEq V] in
theorem On.map (x : On P u) (A : Change V K) : On (A * P) (A *ᵥ u) := by
  obtain ⟨a,rfl⟩ := x
  exact ⟨a,(mulVec_mulVec ..).symm⟩

omit [DecidableEq V] in
theorem On.energy (p : Plane P) (x : On P u) : Polar.energy u = 0 := by
  obtain ⟨a,rfl⟩ := x
  exact p.flat _

omit [DecidableEq V] in
theorem On.polar (p : Plane P) (x : On P u) (y : On P v) : Polar.polar u v = 0 := by
  rw [Polar.polar,(x.add y).energy p,x.energy p,y.energy p,sub_zero,sub_zero]

theorem graph_on (J : Finset V) (A : Matrix V V K) :
    On (graph J A) u ↔ bot J u = A *ᵥ top J u := by
  constructor
  · rintro ⟨x,rfl⟩; rw [graph_vec,top_put,bot_put]
  · intro g; exact ⟨top J u,by rw [graph_vec,← g,put_parts]⟩

theorem Plane.selfdual (p : Plane P) (test : ∀ v, On P v → Polar.polar v u = 0) : On P u := by
  obtain ⟨J,w⟩ := p.chart
  have s := Same.norm w
  rw [w.norm_graph] at s
  apply (s.on_iff _).mpr
  apply (graph_on ..).mpr
  ext i
  let x := Star.unitVec K i
  have e := test _ (s.of_on (show On (graph J (slope P J)) _ from
    ⟨x,graph_vec ..⟩))
  rw [polar_eq J,top_put,bot_put,Star.alternate (w.alt p) (top J u) x,
    ← sub_eq_add_neg,sub_eq_zero] at e
  simpa only [x,Star.unit_dot] using e

omit [DecidableEq V] in
theorem Apart.symm (h : Apart P R) : Apart R P := fun x a b => h x b a

def both (P R : Rep V K) : Change V K :=
  Matrix.of fun i => Sum.elim (P i) (R i)

theorem both_mv (P R : Rep V K) (x : H V → K) :
    both P R *ᵥ x = P *ᵥ (x ∘ inl) + R *ᵥ (x ∘ inr) := by
  ext i; rw [mulVec,dotProduct,Fintype.sum_sum_type]; rfl

theorem Apart.unit (p : Plane P) (r : Plane R) (g : Apart P R) : IsUnit (both P R).det := by
  rw [unit_iff]
  intro x h
  rw [both_mv,add_eq_zero_iff_eq_neg] at h
  have z := g _ (show On P _ from ⟨_,rfl⟩)
    (show On R _ from ⟨-(x ∘ inr),by rw [mulVec_neg,← h]⟩)
  have a := p.inj (z.trans (mulVec_zero _).symm)
  have b := r.inj ((neg_eq_zero.mp (h.symm.trans z)).trans (mulVec_zero _).symm)
  ext i; cases i with
  | inl i => exact congrFun a i
  | inr i => exact congrFun b i

theorem Apart.decompose (p : Plane P) (r : Plane R) (g : Apart P R) (x : H V → K) :
    ∃ u v, On P u ∧ On R v ∧ u + v = x := by
  obtain ⟨z,h⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((both P R).isUnit_iff_isUnit_det.mpr (g.unit p r))) x
  rw [both_mv] at h
  exact ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,h⟩

end FastLDMI.Polar
