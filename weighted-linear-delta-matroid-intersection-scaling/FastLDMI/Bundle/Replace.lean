import FastLDMI.Bundle.Boundary

/-!
# A single scalar test for all replacements of a child

The test is extracted once from a transverse example and depends only
on the fixed external context and the other children.
-/
open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar.Bundle
variable {V I K : Type} [Field K] [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V]
  {g : V → I} {P Q : Family g K} {E : Rep V K} {i : I} {x y : H V → K}
  {h : Part g i} {v w : Part g i → K}

theorem Witness.detect (f : Witness P E i h v x)
    (e : Plane E) (p : ∀ j, Plane (P j)) (t : Apart (direct g P) E) (a : Ray h v (P i))
    (q : Plane (Q i)) (b : Ray h w (Q i)) (k : ∀ j, j ≠ i → P j = Q j) :
    Apart (direct g Q) E ↔ Tests (Q i) h (Y h (atH g i x)) := by
  rw [b.tests,dotProduct_comm]
  constructor
  · intro g' d
    have z : x = 0 := (f.rest.change k).closed g' ((b.on_iff q).mpr
      ⟨⟨0,by rw [f.flat,zero_smul]⟩,d⟩)
    exact f.pairs (by rw [z,atH_zero]; exact dotProduct_zero _)
  intro n z hz he
  have s : Rest P E i z := (Rest.of_on he hz i).change fun j u => (k j u).symm
  have u := (on_iff g Q _).mp hz i
  obtain ⟨c,d⟩ := b.narrow _ u
  have m := f.rest.polar e p s
  rw [polar_eq (Polar.flat h)] at m
  change X h (atH g i x) ⬝ᵥ Y h (atH g i z) + X h (atH g i z) ⬝ᵥ Y h (atH g i x) = 0 at m
  rw [f.flat,d,zero_dotProduct,zero_add,smul_dotProduct,smul_eq_mul] at m
  rw [(mul_eq_zero.mp m).resolve_right n,zero_smul] at d
  let l := (v ⬝ᵥ Y h (atH g i z)) / (v ⬝ᵥ Y h (atH g i x))
  have r : z - l • x = 0 := by
    apply (s.sub (f.rest.smul _)).closed t
    rw [a.on_iff (p i)]
    constructor
    · refine ⟨0,?_⟩
      change X h (atH g i z) - l • X h (atH g i x) = _
      rw [d,f.flat,smul_zero,sub_zero,zero_smul]
    · change v ⬝ᵥ (Y h (atH g i z) - l • Y h (atH g i x)) = 0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ f.pairs,sub_self]
  have j := b.perpendicular q u
  rw [sub_eq_zero.mp r] at j
  change w ⬝ᵥ (l • Y h (atH g i x)) = 0 at j
  rw [dotProduct_smul,smul_eq_mul] at j
  rw [sub_eq_zero.mp r,(mul_eq_zero.mp j).resolve_right n,zero_smul]

theorem detect (e : Plane E) (p : ∀ j, Plane (P j)) (t : Apart (direct g P) E)
    (a : Ray h v (P i)) :
    ∃ r : Part g i → K, r ≠ 0 ∧ Tests (P i) h r ∧
      ∀ (Q : Family g K) w, Plane (Q i) → Ray h w (Q i) →
        (∀ j, j ≠ i → P j = Q j) → (Apart (direct g Q) E ↔ Tests (Q i) h r) := by
  obtain ⟨x,f⟩ := witness e p t a
  refine ⟨_,?_,(a.tests.mpr (by rw [dotProduct_comm]; exact f.pairs)),
    fun _ _ q b k => f.detect e p t a q b k⟩
  intro r
  exact f.pairs (by rw [r,dotProduct_zero])

end FastLDMI.Polar.Bundle
