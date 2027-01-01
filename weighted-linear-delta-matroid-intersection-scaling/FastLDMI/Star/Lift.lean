import FastLDMI.Star.Testing
import FastLDMI.Star.Upper

/-!
# Scalar extension lemmas for the two halves of the scan
-/
open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star.Generic
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {hub : V → V} {B : Square V K}

omit [Fintype V] [DecidableEq V] in
@[simp] theorem at_zero (a : K) : incl V K a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ (incl V K).injective

omit [Fintype V] [DecidableEq V] in
@[simp] theorem vec_zero : vec (0 : V → K) = 0 := funext fun _ => map_zero _

omit [Fintype V] [DecidableEq V] in
theorem vec_add (u v : V → K) : vec (u+v) = vec u + vec v :=
  funext fun _ => map_add _ _ _

omit [Fintype V] [DecidableEq V] in
theorem vec_sub (u v : V → K) : vec (u-v) = vec u - vec v :=
  funext fun _ => map_sub _ _ _

omit [Fintype V] [DecidableEq V] in
theorem vec_smul (a : K) (v : V → K) : vec (a • v) = incl V K a • vec v :=
  funext fun _ => map_mul _ _ _

omit [Fintype V] in
@[simp] theorem vec_unit (i : V) : vec (unitVec K i) = unitVec (Fn V K) i := by
  ext; simp [vec,delta,apply_ite]

omit [DecidableEq V] in
theorem vec_dot (u v : V → K) : vec u ⬝ᵥ vec v = incl V K (u ⬝ᵥ v) := by
  simp [vec,dotProduct,map_sum,map_mul]

theorem vec_mul (B : Square V K) (v : V → K) :
    vec (B *ᵥ v) = (incl V K).mapMatrix B *ᵥ vec v :=
  funext fun i => (vec_dot (B i) v).symm

omit [Fintype V] in
theorem vec_cut (p : Frame hub) (i : V) (v : V → K) :
    vec (p.cut i v) = p.cut i (vec v) := by
  ext; simp only [vec,Frame.cut]; split <;> simp

theorem inside_map (p : Frame hub) (B : Square V K) :
    (incl V K).mapMatrix (p.inside B) = p.inside ((incl V K).mapMatrix B) := by
  ext; simp only [map_cell,Frame.inside,Matrix.of_apply]; split <;> simp

theorem local_system (p : Frame hub) (fix : ∀ i, hub (hub i) = hub i)
    (alt : Alt B) (c f : V → K) :
    p.Local (build fix alt c) (build fix (p.inside_alt alt) f) :=
  ⟨rfl,rfl,inside_map p B⟩

end
end FastLDMI.Star.Generic
