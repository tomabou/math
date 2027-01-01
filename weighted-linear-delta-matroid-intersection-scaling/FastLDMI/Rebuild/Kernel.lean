import FastLDMI.Rebuild.Border

/-!
# The solution space of the bordered system is a line
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A L : Matrix V V K} {D J : Finset V} {h i : V} {f z w : V → K} {a b : K}
  {P : Rep V K} {u x : H V → K}

def BorderedLine (A : Matrix V V K) (D : Finset V) (f : V → K) : Prop :=
  ∃ z a, Border A D f z a ∧ (z ≠ 0 ∨ a ≠ 0) ∧
    ∀ w b, Border A D f w b → ∃ c : K, w = c • z ∧ b = c * a

theorem Border.nonzero (l : IsUnit L.det) (e : Border A D (L h) z a)
    (n : z ≠ 0 ∨ a ≠ 0) : physicalVec A (L h) z a ≠ 0 := by
  intro k
  obtain ⟨_,t⟩ := e.flat l
  rw [k,mulVec_zero] at t
  exact n.elim (fun m => m (congrArg pos k)) (fun m => m t.symm)

theorem Border.prop (l : IsUnit L.det)
    (e : Border A D (L h) z a) (u : Border A D (L h) w b) (c : K)
    (v : physicalVec A (L h) w b = c • physicalVec A (L h) z a) :
    w = c • z ∧ b = c * a := by
  refine ⟨congrArg pos v,?_⟩
  have t := (u.flat l).2
  rw [v,mulVec_smul] at t
  exact t.symm.trans (congrArg (c * ·) (e.flat l).2)

structure BranchChart (A L : Matrix V V K) (D J : Finset V) (h i : V) : Prop where
  unit : IsUnit L.det
  alt : Alt A
  single : Single h J i
  showAt : Shows (screen L A * graph D 0) J

namespace BranchChart
variable (t : BranchChart A L D J h i)
include t

theorem plane : Plane (screen L A * graph D 0) :=
  (screen_iso t.unit t.alt).map (coord_plane D)

theorem scale (u : Border A D (L h) w b) :
    ∃ c : K, screen L A *ᵥ physicalVec A (L h) w b =
      c • primitive (screen L A * graph D 0) h J i :=
  ⟨_,single_line t.showAt t.plane t.single (u.on.map _) (u.flat t.unit).1⟩

theorem line : BorderedLine A D (L h) := by
  obtain ⟨v,e⟩ := t.showAt.primitive t.plane t.single
  rw [← mulVec_mulVec] at e
  have y : Y h (screen L A *ᵥ graph D 0 *ᵥ v) = 0 := by rw [e,Y,bot_put]
  obtain ⟨z,a,o,k⟩ := border_of_flat t.unit (show On (graph D 0) _ from ⟨v,rfl⟩) y
  refine ⟨z,a,o,?_,fun w b u => ?_⟩
  · by_contra! n
    have m := primitive_one t.showAt t.plane h i
    unfold primitive at m
    rw [← e,← k,n.1,n.2] at m
    have j : physicalVec A (L h) 0 0 = 0 := by
      refine pos_mom rfl ?_
      change A *ᵥ 0 + (0:K) • L h = 0; simp
    rw [j,mulVec_zero] at m
    exact zero_ne_one m
  obtain ⟨c,r⟩ := t.scale u
  refine ⟨c,o.prop t.unit u c ?_⟩
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((screen L A).isUnit_iff_isUnit_det.mpr (screen_iso t.unit t.alt).unit)
  rw [r,k,mulVec_smul,e]; rfl

theorem nonzero_scale (u : Border A D (L h) w b) (n : w ≠ 0 ∨ b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ screen L A *ᵥ physicalVec A (L h) w b =
      c • primitive (screen L A * graph D 0) h J i := by
  obtain ⟨c,r⟩ := t.scale u
  refine ⟨c,fun z => ?_,r⟩
  rw [z,zero_smul] at r
  exact u.nonzero t.unit n (unit_iff.mp (screen_iso t.unit t.alt).unit _ r)

end BranchChart
end
end FastLDMI.Polar
