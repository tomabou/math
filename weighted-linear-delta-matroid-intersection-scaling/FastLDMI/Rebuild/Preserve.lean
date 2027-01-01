import FastLDMI.Rebuild.Flat

/-!
# Invariance of the spanning property

Only invertibility on the flat quotient and total singularity are
required for this step. The scalar action on probes is the transpose.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {A : Change V K} {P R : Rep V K} {v r : V → K} {h k : V}
  {q s : V → ℤ} {l : ℤ} {F G : Rep V K → Prop}

theorem ray_of_narrow (p : Plane P) (n : v ≠ 0)
    (g : ∃ x, On P x ∧ X h x = v)
    (u : ∀ y, On P y → ∃ t : K, X h y = t • v) : Ray h v P := by
  refine ⟨n,?_,u⟩
  obtain ⟨x,m,e⟩ := g
  apply p.selfdual
  intro y hy
  have a := m.energy p
  rw [energy_eq (flat h)] at a
  change X h x ⬝ᵥ Y h x = 0 at a
  rw [e] at a
  obtain ⟨c,d⟩ := u _ hy
  have b := on_polar p m hy h
  rw [e,d,smul_dotProduct,a,smul_zero,add_zero] at b
  rw [polar_eq (flat h),top_put,bot_put,dotProduct_zero,zero_add]
  exact b

theorem FlatAction.ray (u : FlatAction k h A) (e : Iso A) (p : Plane P) (a : Ray h v P) :
    Ray k (xBlock k h A *ᵥ v) (A * P) := by
  refine ray_of_narrow (e.map p) ?_ ?_ ?_
  · have i := Matrix.mulVec_injective_iff_isUnit.mpr
      ((xBlock k h A).isUnit_iff_isUnit_det.mpr (u.unit e))
    exact fun z => a.ne (i (z.trans (mulVec_zero _).symm))
  · exact ⟨_,a.line.map A,by rw [u _,X,top_put]⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨t,b⟩ := a.narrow _ ⟨x,rfl⟩
    exact ⟨t,by rw [← mulVec_mulVec,u _,b,mulVec_smul]⟩

theorem FlatAction.tests (u : FlatAction k h A) (e : Iso A) (p : Plane P)
    (a : Ray h v P) (r : V → K) :
    Tests (A * P) k r ↔ Tests P h ((xBlock k h A)ᵀ *ᵥ r) := by
  rw [(u.ray e p a).tests,a.tests,dotProduct_mulVec,mulVec_transpose]

theorem Full.transform (t : Full h F) (u : FlatAction k h A) (e : Iso A)
    (source : ∀ R, G R → ∃ P, F P ∧ Same (A * P) R)
    (target : ∀ P, F P → ∃ R, G R ∧ Same (A * P) R) : Full k G := by
  constructor
  · intro R y
    obtain ⟨P,x,g⟩ := source _ y
    exact g.plane (e.map (t.plane P x))
  · intro R y
    obtain ⟨P,x,g⟩ := source _ y
    obtain ⟨v,b⟩ := t.lines _ x
    exact ⟨_,(u.ray e (t.plane P x) b).same g⟩
  · intro r n
    obtain ⟨P,x,y⟩ := t.tests _ (u.probe e n)
    obtain ⟨v,b⟩ := t.lines _ x
    obtain ⟨R,z,g⟩ := target P x
    exact ⟨R,z,(g.tests _ _).mp ((u.tests e (t.plane _ x) b r).mpr y)⟩

theorem Along.full (d : Along q k s h l A) (w : 0 < l) (t : Full h F)
    (source : ∀ R, G R → ∃ P, F P ∧ Same (prime q k s h l A * P) R)
    (target : ∀ P, F P → ∃ R, G R ∧ Same (prime q k s h l A * P) R) : Full k G :=
  t.transform (d.action w) d.high.leading.toIso source target

end FastLDMI.Polar
