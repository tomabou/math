import FastLDMI.Rebuild.Join

/-!
# The bordered system for one new hub

For a selected set D the position part z vanishes off D and the
momentum part vanishes on D. At a branch the additional flat condition
gives the bordered alternating system. We work with the zero extension
of z, so the equations apply even to the empty restriction.
-/

open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A L : Matrix V V K} {D J : Finset V} {h i : V} {f z w : V → K} {a b : K}
  {P : Rep V K} {u x : H V → K}

def screen (L A : Matrix V V K) := basis L * slide (-A)

theorem screen_iso (l : IsUnit L.det) (e : Alt A) : Iso (screen L A) :=
  (basis_iso l).mul (slide_iso (alt_neg e))

theorem screen_projects (L A : Matrix V V K) : Projects (screen L A) L :=
  (projects_basis _).slide_right _

theorem screen_mom (L A : Matrix V V K) (x : H V → K) :
    mom (screen L A *ᵥ x) = (L⁻¹)ᵀ *ᵥ (mom x - A *ᵥ pos x) := by
  rw [screen,← mulVec_mulVec,basis_mv,slide_mv,neg_mulVec,sub_eq_add_neg,add_comm]
  rfl

theorem y_iff (h : V) (x : H V → K) :
    Y h x = 0 ↔ pos x h = 0 ∧ ∀ i, i ≠ h → mom x i = 0 := by
  constructor
  · intro e
    refine ⟨by simpa [Y,bot,flat,other,spot,pos] using congrFun e h,fun i d => ?_⟩
    simpa [Y,bot,flat,other,spot,mom,d] using congrFun e i
  · rintro ⟨e,u⟩
    ext i
    by_cases d : i = h
    · subst i; simpa [Y,bot,flat,other,spot,pos] using e
    simpa [Y,bot,flat,other,spot,mom,d] using u _ d

theorem y_form (h : V) (x : H V → K) (a : K) :
    Y h x = 0 ∧ mom x h = a ↔ pos x h = 0 ∧ mom x = a • Star.unitVec K h := by
  rw [y_iff]
  constructor
  · rintro ⟨⟨e,u⟩,rfl⟩
    refine ⟨e,?_⟩
    ext i
    by_cases d : i = h
    · subst i; simp
    simpa [Ne.symm d] using u i d
  · rintro ⟨e,r⟩
    rw [r]
    exact ⟨⟨e,fun i n => by simp [Ne.symm n]⟩,by simp⟩

theorem transpose_unit (L : Matrix V V K) (h : V) :
    Lᵀ *ᵥ Star.unitVec K h = L h := by ext; simp [Star.unitVec]

theorem screen_flat (l : IsUnit L.det) (A : Matrix V V K) (h : V)
    (x : H V → K) (a : K) :
    Y h (screen L A *ᵥ x) = 0 ∧ mom (screen L A *ᵥ x) h = a ↔
      L h ⬝ᵥ pos x = 0 ∧ mom x = A *ᵥ pos x + a • L h := by
  rw [y_form,screen_projects _ _ _,screen_mom]
  refine and_congr_right fun _ => ⟨fun k => ?_,fun e => ?_⟩
  · have t := congrArg (Lᵀ *ᵥ ·) k
    dsimp only at t
    rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ l,transpose_one,
      one_mulVec,mulVec_smul,transpose_unit] at t
    exact sub_eq_iff_eq_add'.mp t
  rw [e,add_sub_cancel_left,mulVec_smul,← transpose_unit L h,mulVec_mulVec,
    ← transpose_mul,mul_nonsing_inv _ l,transpose_one,one_mulVec]

def physicalVec (A : Matrix V V K) (f z : V → K) (a : K) :=
  Sum.elim z (A *ᵥ z + a • f)

structure Border (A : Matrix V V K) (D : Finset V) (f z : V → K) (a : K) : Prop where
  supp : Supp D z
  eq : ∀ j ∈ D, (A *ᵥ z) j + a * f j = 0
  last : f ⬝ᵥ z = 0

theorem Border.on (t : Border A D f z a) :
    On (graph D 0) (physicalVec A f z a) := coord_on.mpr ⟨t.supp,t.eq⟩

theorem Border.flat (l : IsUnit L.det) (t : Border A D (L h) z a) :
    Y h (screen L A *ᵥ physicalVec A (L h) z a) = 0 ∧
      mom (screen L A *ᵥ physicalVec A (L h) z a) h = a :=
  (screen_flat l _ _ _ _).mpr ⟨t.last,rfl⟩

theorem border_of_flat (l : IsUnit L.det) (v : On (graph D 0) x)
    (y : Y h (screen L A *ᵥ x) = 0) :
    ∃ z a, Border A D (L h) z a ∧ physicalVec A (L h) z a = x := by
  let a := mom (screen L A *ᵥ x) h
  obtain ⟨k,g⟩ := (screen_flat l A h x a).mp ⟨y,rfl⟩
  obtain ⟨w,t⟩ := coord_on.mp v
  rw [g] at t
  exact ⟨pos x,a,⟨w,t,k⟩,pos_mom rfl g.symm⟩

def primitive (P : Rep V K) (h : V) (J : Finset V) (i : V) :=
  put (flat h) (stem i (slope P J)) 0

theorem primitive_one (s : Shows P J) (p : Plane P) (h i : V) :
    X h (primitive P h J i) i = 1 := by
  rw [primitive,X,top_put,stem_cell,(s.alt p).diag,if_pos rfl,add_zero]

theorem single_line (s : Shows P J) (p : Plane P) (d : Single h J i)
    (v : On P u) (y : Y h u = 0) : u = X h u i • primitive P h J i := by
  have o := s.primitive p d
  apply sub_eq_zero.mp
  apply (v.sub (o.smul _)).erase s
  apply d.top_zero_iff.mpr
  constructor
  · change X h u i - X h u i * X h (primitive P h J i) i = 0
    rw [primitive_one s p,mul_one,sub_self]
  · intro j _
    change (Y h u - X h u i • Y h (primitive P h J i)) j = 0
    rw [y,primitive,Y,bot_put,smul_zero,sub_zero]; rfl

end
end FastLDMI.Polar
