import FastLDMI.Polar.Complement

/-!
# A plane supported by a single line

Such a plane is determined by the line. We also construct a plane
representing any given nonzero line. No choice of a generic scalar
in the base field is needed.
-/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {u : H V → K} {v r : V → K} {h i : V}

theorem Ray.on_iff (p : Plane P) (g : Ray h v P) :
    On P u ↔ (∃ t : K, X h u = t • v) ∧ v ⬝ᵥ Y h u = 0 := by
  refine ⟨fun x => ⟨g.narrow _ x,g.perpendicular p x⟩,?_⟩
  rintro ⟨⟨t,e⟩,f⟩
  apply p.selfdual
  intro y hy
  obtain ⟨a,q⟩ := g.narrow _ hy
  rw [polar_eq (flat h)]
  change X h y ⬝ᵥ Y h u + X h u ⬝ᵥ Y h y = 0
  rw [e,q,smul_dotProduct,smul_dotProduct,g.perpendicular p hy,f,smul_zero,smul_zero,add_zero]

theorem Ray.unit (h i : V) :
    Ray h (Star.unitVec K i) (graph (pattern i h) 0) := by
  have a : Alt (0 : Matrix V V K) := by constructor <;> intros <;> simp
  have b : Centered i (0 : Matrix V V K) := fun _ _ _ _ => rfl
  simpa only [stem,zero_mulVec,add_zero] using b.ray a (single_pattern i h)

theorem Ray.rescale (p : Plane P) (g : Ray h v P) {t : K} (n : t ≠ 0) :
    Ray h (t • v) P := by
  refine ⟨smul_ne_zero n g.ne,?_,?_⟩
  · rw [g.on_iff p,X,Y,top_put,bot_put,dotProduct_zero]
    exact ⟨⟨t,rfl⟩,rfl⟩
  · intro y hy
    obtain ⟨b,q⟩ := g.narrow _ hy
    exact ⟨b / t,by rw [smul_smul,div_mul_cancel₀ _ n,q]⟩

def spoke (i : V) (v : V → K) :=
  vecMulVec v (Star.unitVec K i) - vecMulVec (Star.unitVec K i) v

omit [Fintype V] in
theorem spoke_alt (i : V) (v : V → K) : Alt (spoke i v) := by
  constructor
  · intro j; simp [spoke,vecMulVec_apply,mul_comm]
  · intro j k; simp [spoke,vecMulVec_apply,mul_comm]

omit [Fintype V] in
theorem spoke_centered (i : V) (v : V → K) : Centered i (spoke i v) := by
  intro j p k q
  simp [spoke,vecMulVec_apply,Star.delta,Ne.symm p,Ne.symm q]

theorem spoke_stem (one : v i = 1) : stem i (spoke i v) = v := by
  ext j
  rw [stem_cell]
  by_cases e : j = i
  · subst j; simp [spoke,vecMulVec_apply,one]
  · simp [spoke,vecMulVec_apply,Star.delta,Ne.symm e]

theorem ray_exists (h : V) (n : v ≠ 0) : ∃ P, Plane P ∧ Ray h v P := by
  obtain ⟨i,nz⟩ : ∃ i, v i ≠ 0 := by by_contra g; exact n (funext fun i =>
    by by_contra z; exact g ⟨i,z⟩)
  let w := (v i)⁻¹ • v
  have one : w i = 1 := inv_mul_cancel₀ nz
  have y := (spoke_centered i w).ray (spoke_alt ..) (single_pattern i h)
  rw [spoke_stem one] at y
  have p := (graph_plane (pattern i h) _).mpr (spoke_alt i w)
  refine ⟨_,p,?_⟩
  have g := y.rescale p nz
  rwa [show v i • w = v from smul_inv_smul₀ nz v] at g

end
end FastLDMI.Polar
