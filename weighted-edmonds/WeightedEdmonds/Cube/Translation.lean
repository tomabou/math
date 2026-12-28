import WeightedEdmonds.Cube.Pullback
import WeightedEdmonds.Valuation.Residue

/-!
# Normalization of local scalar relations

Every nonzero scalar polynomial is nonzero at the noisy point, provided
the noise scale is nonzero and the scalar field realizes the ambient
value group. This follows from the two Gauss tests and an explicit
inverse affine substitution. Raw sparse relations therefore suffice for
the representative lemma.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial

variable {I K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}

theorem noise_injective (ι : K →+* L) (b : I → L) {s : K} (hs : s ≠ 0) :
    Function.Injective (noise ι b s) := by
  let back : MvPolynomial I L →+* MvPolynomial I L :=
    eval₂Hom C (fun i => C ((ι s)⁻¹) * (X i - C (b i)))
  have hinv : C (ι s) * C ((ι s)⁻¹) = (1 : MvPolynomial I L) := by
    have hi : ι s ≠ 0 := fun he => hs (ι.injective (he.trans (map_zero ι).symm))
    rw [← map_mul,mul_inv_cancel₀ hi,map_one]
  have h (p : MvPolynomial I K) : back (noise ι b s p) = MvPolynomial.map ι p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [noise,back,eval₂Hom_C,RingHom.comp_apply,map_C]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp,map_X]
      have hi : back (noise ι b s (X i)) = X i := by
        rw [noise,eval₂Hom_X',map_add,map_mul]
        unfold back
        rw [eval₂Hom_C,eval₂Hom_C,
          eval₂Hom_X',← mul_assoc,hinv,one_mul]
        ring
      rw [hi]
  intro p q hpq
  apply MvPolynomial.map_injective _ ι.injective
  rw [← h,← h,hpq]

namespace Gauss

variable (G : Gauss I K O)

/-- Every nonzero ambient scalar can be normalized by a base scalar. -/
def SameValues : Prop := ∀ x : L, x ≠ 0 → ∃ a : K, UnitAt O (G.ι a * x)

theorem faithful (hs : G.s ≠ 0) (hv : G.SameValues)
    (p : MvPolynomial I K) (hp : p ≠ 0) : eval₂Hom G.ι G.y p ≠ 0 := by
  intro he
  apply hp
  apply noise_injective G.ι G.b hs
  rw [map_zero]
  ext d
  rw [coeff_zero]
  by_contra hn
  obtain ⟨a,ha⟩ := hv _ hn
  have hz : eval₂Hom G.ι G.y (C a * p) = 0 := by rw [map_mul,he,mul_zero]
  have ht := (G.unit (C a * p) (hz.symm ▸ O.zero_mem)).mpr
    (show ∃ e, UnitAt O (coeff e (noise G.ι G.b G.s (C a * p))) from by
      refine ⟨d,?_⟩
      rw [map_mul,noise,eval₂Hom_C,RingHom.comp_apply,coeff_C_mul]
      exact ha)
  exact ht.ne_zero hz

structure RawRelation (S : Set I) (p : MvPolynomial I K) : Prop where
  vanishes : eval₂Hom G.ι G.b p = 0
  nonzero : p ≠ 0
  multi : ∀ i, degreeOf i p ≤ 1
  support : ∀ i ∉ S, degreeOf i p = 0

theorem normalize_relation (hs : G.s ≠ 0) (hv : G.SameValues)
    {S : Set I} {p : MvPolynomial I K} (hp : G.RawRelation S p) :
    ∃ q, G.Relation S q := by
  obtain ⟨a,ha⟩ := hv _ (G.faithful hs hv p hp.nonzero)
  refine ⟨C a * p,?_,?_,fun i => (degreeOf_C_mul_le _ i _).trans (hp.multi i),?_⟩
  · rw [map_mul,hp.vanishes,mul_zero]
  · rw [map_mul,eval₂Hom_C]
    exact ha
  · intro i hi
    exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ i _).trans (hp.support i hi).le)

end Gauss

end WeightedCube.Jet

end

/-!
# Representatives for polynomially parametrized observations

The companion counting lemma supplies a multiaffine relation on a chosen
subset of R+1 entries. Restriction to those entries and renaming extends
the relation to the full table. The representatives result now follows
from the parameter count and the noisy chart alone.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet.Gauss

open MvPolynomial

variable {I J K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}
    [Fintype I] [Fintype J] (G : Gauss I K O)
    {R u : ℕ}

theorem sparse_from_parameters
    (g : I → MvPolynomial J K) (hg : ∀ i, (g i).totalDegree ≤ u)
    (x : J → L) (hb : ∀ i, eval₂Hom G.ι x (g i) = G.b i)
    (hc : (Fintype.card J + u * (R+1)).choose (u * (R+1)) < 2 ^ (R+1))
    (S : Set I) (hS : R < Nat.card S) : ∃ p, G.RawRelation S p := by
  classical
  have hl : R+1 ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card]
    exact hS
  let t : Fin (R+1) → S := (Fintype.equivFin S).symm ∘ Fin.castLE hl
  let e : Fin (R+1) → I := Subtype.val ∘ t
  have hi : Function.Injective e := by
    intro i j he
    have hh : t i = t j := Subtype.ext he
    have ha := (Fintype.equivFin S).symm.injective hh
    exact Fin.ext (congrArg (@Fin.val (Fintype.card S)) ha)
  obtain ⟨p,hm,hp,hv⟩ := Weighted.Count.relation_multiaffine (g ∘ e)
    (fun i => hg _) (by rw [Fintype.card_fin]; exact hc)
  have hz (i : I) (he : i ∉ Set.range e) : degreeOf i (rename e p) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro d hd
    apply le_of_eq
    apply mem_support_notMem_vars_zero hd
    intro hh
    obtain ⟨a,_,ha⟩ := mem_vars_rename _ _ hh
    exact he ⟨a,ha⟩
  refine ⟨rename e p,?_,?_,?_,?_⟩
  · have hq := congrArg (eval₂Hom G.ι x) hv
    rw [map_aeval,map_zero] at hq
    have hι : (eval₂Hom G.ι x).comp (algebraMap K (MvPolynomial J K)) = G.ι := by
      apply RingHom.ext
      intro a
      exact eval₂Hom_C _ _ _
    simp only [hι,Function.comp_apply,hb] at hq
    change eval₂ G.ι G.b (rename e p) = _
    rw [eval₂_rename]
    exact hq
  · intro hh
    exact hp (rename_injective e hi (hh.trans (map_zero _).symm))
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h
      rw [degreeOf_rename_of_injective hi]
      exact hm a
    · rw [hz i h]
      exact Nat.zero_le _
  · intro i h
    apply hz i
    rintro ⟨a,rfl⟩
    exact h (t a).property

end WeightedCube.Jet.Gauss

end

/-!
# Finite construction of all bounded functional generators

The matrix below is written with a jet index for each row and a scalar
test for each column. A minimum
valuation minor produces the inverse rows of the bounded dual module.
For a spanning family of integral tests the extra identity columns are
unnecessary once the integral center and the degree bound are known.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Minor Passage

variable {I T K L Γ : Type*} [Field K] [Field L] {O : Subring L} [Fintype I]
    {D M : ℕ}

def coefficients (D : ℕ) (f : T → MvPolynomial I L) :
    Matrix (Index I D) T L :=
  Matrix.of fun a t => coeff a.d (f t)

def output (a : Index I D → L) : I → L := fun i => functional a (X i)

theorem functional_smul (a : Index I D → L) (x : O) (p : MvPolynomial I L) :
    functional a (x • p) = x.val * functional a p := by
  rw [Subring.smul_def,smul_eq_C_mul,functional_C_mul]

theorem functional_zero_on_span {a : Index I D → L} {f : T → MvPolynomial I L}
    (hf : ∀ t, functional a (f t) = 0) {p : MvPolynomial I L}
    (hp : p ∈ Submodule.span O (Set.range f)) : functional a p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨t,rfl⟩ := hp; exact hf t
  | zero => simp [functional]
  | add p q _ _ hp hq => rw [functional_add,hp,hq,zero_add]
  | smul x p _ hp => rw [functional_smul,hp,mul_zero]

theorem functional_integral_on_span {a : Index I D → L} {f : T → MvPolynomial I L}
    (hf : ∀ t, functional a (f t) ∈ O) {p : MvPolynomial I L}
    (hp : p ∈ Submodule.span O (Set.range f)) : functional a p ∈ O := by
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨t,rfl⟩ := hp; exact hf t
  | zero => simp [functional]
  | add p q _ _ hp hq => rw [functional_add]; exact O.add_mem hp hq
  | smul x p _ hp => rw [functional_smul]; exact O.mul_mem x.2 hp

namespace Chart

variable (A : Chart I K O) {f : T → MvPolynomial I L}

/-- The tests span all centered monomials through degree D. -/
theorem independent_coefficients (hy : ∀ i, A.y i ∈ O) (hm : D ≤ M)
    (hspan : A.layer M ≤ Submodule.span O (Set.range f)) :
    LinearIndependent L (coefficients D f).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hf (t : T) : functional a (f t) = 0 := by
    simpa only [functional,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      coefficients,Matrix.row,Matrix.of_apply] using congrFun ha t
  intro b
  have h := functional_zero_on_span hf
    (hspan (A.monotone (b.le.trans hm) (A.monomial_mem hy b.d)))
  rwa [functional_monomial,mul_one] at h

theorem bounded_iff (hspan : A.layer M = Submodule.span O (Set.range f))
    (a : Index I D → L) : A.Bounded M a ↔ ∀ t, functional a (f t) ∈ O := by
  constructor
  · intro ha t
    apply A.bounded_layer ha
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  · intro hf p hp
    apply functional_integral_on_span hf
    rw [← hspan]
    exact A.test_mem hp

variable [DecidableEq (Index I D)]

/-- The pivot inverse rows define bounded functionals. -/
theorem inverse_bounded (hspan : A.layer M = Submodule.span O (Set.range f))
    {p : Index I D → T} {N : Matrix (Index I D) T O}
    (hn : Normalized O.subtype (coefficients D f) p N) (b : Index I D) :
    A.Bounded M ((cols (coefficients D f) p)⁻¹ b) := by
  apply (A.bounded_iff hspan _).mpr
  intro t
  have he : functional ((cols (coefficients D f) p)⁻¹ b) (f t) = (N b t : L) := by
    have h := congrArg (fun Q => Q b t) hn.2
    exact h.symm
  rw [he]
  exact (N b t).2

end Chart

section Extension

variable {L' : Type*} [Field L'] {O' : Subring L'}

theorem output_map (ψ : L →+* L') (a : Index I D → L) :
    ψ ∘ output a = output (ψ ∘ a) := by
  funext i
  simp only [Function.comp_apply,output,functional,map_sum,map_mul,← coeff_map,map_X]

/-- Recover each coefficient of an extended functional from its values
on the original pivot columns. -/
theorem recover [DecidableEq (Index I D)] (ψ : L →+* L')
    (f : T → MvPolynomial I L) (p : Index I D → T)
    (hn : (cols (coefficients D f) p).det ≠ 0)
    (a : Index I D → L') (i : Index I D) :
    (∑ j, functional a (MvPolynomial.map ψ (f (p j))) *
      ψ ((cols (coefficients D f) p)⁻¹ j i)) = a i := by
  let C₀ := cols (coefficients D f) p
  have hC (k : Index I D) :
      (∑ j, ψ (coeff k.d (f (p j))) * ψ (C₀⁻¹ j i)) = if k = i then 1 else 0 := by
    have he : (∑ j, coeff k.d (f (p j)) * C₀⁻¹ j i) = if k = i then 1 else 0 := by
      change (C₀ * C₀⁻¹) k i = _
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_apply]
    rw [← show ψ (∑ j, coeff k.d (f (p j)) * C₀⁻¹ j i) =
      if k = i then 1 else 0 by rw [he]; split <;> simp]
    simp only [map_sum,map_mul]
  change (∑ j, functional a (MvPolynomial.map ψ (f (p j))) * ψ (C₀⁻¹ j i)) = _
  simp only [functional,coeff_map,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hC]
  simp

theorem output_sum {J : Type*} [Fintype J] (c : J → L) (u : J → Index I D → L) :
    output (fun b => ∑ j, c j * u j b) = ∑ j, c j • output (u j) := by
  funext i
  simp only [output,functional,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-- Integral values on the selected tests suffice after extending scalars. -/
theorem inverse_span_by_values [DecidableEq (Index I D)] (ψ : L →+* L')
    (f : T → MvPolynomial I L) (p : Index I D → T)
    (hn : (cols (coefficients D f) p).det ≠ 0)
    (a : Index I D → L')
    (hval : ∀ t, functional a (MvPolynomial.map ψ (f t)) ∈ O') :
    output a ∈ Submodule.span O' (Set.range fun j =>
      ψ ∘ output ((cols (coefficients D f) p)⁻¹ j)) := by
  let c := fun j => (⟨functional a (MvPolynomial.map ψ (f (p j))),
    hval _⟩ : O')
  let v := fun j => (cols (coefficients D f) p)⁻¹ j
  have he : (fun b => ∑ j, (c j : L') * (ψ ∘ v j) b) = a :=
    funext (recover ψ f p hn a)
  apply (Submodule.mem_span_range_iff_exists_fun O').mpr
  refine ⟨c,?_⟩
  have hh := output_sum (fun j => (c j : L')) (fun j => ψ ∘ v j)
  rw [he] at hh
  simp only [Subring.smul_def,output_map]
  exact hh.symm

/-- Scalar extension of the dual generators only requires that the
chosen original tests remain integral in the new filtration. -/
theorem inverse_span [DecidableEq (Index I D)] (A' : Chart I K O') (ψ : L →+* L')
    (f : T → MvPolynomial I L) (p : Index I D → T)
    (hn : (cols (coefficients D f) p).det ≠ 0)
    (htest : ∀ t, MvPolynomial.map ψ (f t) ∈ A'.layer M)
    {u : I → L'} (hu : u ∈ A'.Lambda D M) :
    u ∈ Submodule.span O' (Set.range fun j =>
      ψ ∘ output ((cols (coefficients D f) p)⁻¹ j)) := by
  obtain ⟨a,ha,hu⟩ := hu
  rw [show u = output a from funext hu]
  exact inverse_span_by_values ψ f p hn a (fun t => A'.bounded_layer ha (htest t))

end Extension

end WeightedCube.Jet

end

/-!
# Transport of the coordinate generators

The pullback matrix maps the shifted center to the original point.
It suffices to check integrality for the pulled-back finite test family.
The coefficient projection intertwines this matrix with translation of
its polynomial variables. These hypotheses imply the generator inclusion
used by the covariant second cube.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Minor

variable {I J K L L' T : Type*} [Field K] [Field L] [Field L']
    {O : Subring L} {O' : Subring L'} [Fintype I] {D M : ℕ}

theorem output_pull [Fintype J] (T : Matrix I J L) (a : Index J D → L) :
    output (pull (linearInput T) a) = T.mulVec (output a) := by
  funext i
  rw [output,functional_pull (linearInput_positive T),subst_X,linearInput,functional_sum]
  simp only [Matrix.mulVec,dotProduct,functional_C_mul,output]

variable [DecidableEq (Index I D)]

/-- A generating list with the point and the coordinate parts of all
pivot inverse rows. -/
def augmented (y : I → L) (f : T → MvPolynomial I L) (p : Index I D → T) :
    Option (Index I D) → I → L
  | none => y
  | some j => output ((cols (coefficients D f) p)⁻¹ j)

theorem augmented_mem (A : Chart I K O) (f : T → MvPolynomial I L) (p : Index I D → T)
    (hb : ∀ j, A.Bounded M ((cols (coefficients D f) p)⁻¹ j)) (j : Option (Index I D)) :
    ∃ c : L, (fun i => augmented A.y f p j i - c * A.y i) ∈ A.Lambda D M := by
  cases j with
  | none =>
    refine ⟨1,fun _ => 0,?_,?_⟩
    · intro q _
      simp [functional]
    · intro i
      simp [augmented,functional]
  | some j =>
    refine ⟨0,_,hb j,?_⟩
    intro i
    simp [augmented,output]

/-- Pull back one shifted generator, allowing an integral multiple of the
shifted point as well as an arbitrary bounded functional. -/
theorem transported_span (A' : Chart I K O') (ψ : L →+* L')
    (y : I → L) (f : T → MvPolynomial I L) (p : Index I D → T)
    (hn : (cols (coefficients D f) p).det ≠ 0) (U : Matrix I I L')
    (hy : U.mulVec A'.y = ψ ∘ y)
    (htest : ∀ t, subst (linearInput U) (MvPolynomial.map ψ (f t)) ∈ A'.layer M)
    {u : I → L'} (hu : ∃ c : O', (fun i => u i - c.val * A'.y i) ∈ A'.Lambda D M) :
    U.mulVec u ∈ Submodule.span O' (Set.range fun j => ψ ∘ augmented y f p j) := by
  obtain ⟨c,a,ha,he⟩ := hu
  have hval (t : T) : functional (pull (linearInput U) a)
      (MvPolynomial.map ψ (f t)) ∈ O' := by
    rw [functional_pull (linearInput_positive U)]
    exact A'.bounded_layer ha (htest t)
  have hv := inverse_span_by_values ψ f p hn _ hval
  rw [output_pull] at hv
  have hu' : u = output a + c • A'.y := by
    funext i
    exact (sub_eq_iff_eq_add.mp (he i))
  rw [hu',Matrix.mulVec_add,Matrix.mulVec_smul,hy]
  apply Submodule.add_mem
  · refine Submodule.span_mono ?_ hv
    rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none,rfl⟩)

end WeightedCube.Jet

namespace WeightedCube.NoiseFree

open MvPolynomial Minor Jet

variable {σ I J K L L' T E : Type*} [Field K] [Field L] [Field L']
    {O : Subring L} {O' : Subring L'} [Fintype I] {D M : ℕ}

omit [Fintype I] in
theorem projected_span (P : (I → L) →ₗ[L] MvPolynomial σ L)
    (r : σ → L) (u : J → I → L) {x : I → L}
    (h : x ∈ Submodule.span O (Set.range u)) :
    shift r (P x) ∈ Submodule.span O (Set.range (shift r ∘ (P ∘ u))) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact Submodule.subset_span (Set.mem_range_self j)
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Subring.smul_def,map_smul,smul_eq_C_mul,map_mul,shift_C,← smul_eq_C_mul,
      ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hx

/-- Projection in the extended field. -/
def extendedProjection (ψ : L →+* L') (mask : I → MvPolynomial σ O) :
    (I → L') →ₗ[L'] MvPolynomial σ L' :=
  project (fun i => MvPolynomial.map ψ (MvPolynomial.map O.subtype (mask i)))

theorem project_extended (ψ : L →+* L') (mask : I → MvPolynomial σ O) (u : J → I → L) :
    extendedProjection ψ mask ∘ (fun j => ψ ∘ u j) =
      MvPolynomial.map ψ ∘ generators mask u := by
  funext j
  exact (project_map ψ _ (u j)).symm

theorem transported_generators [DecidableEq (Index I D)] (A' : Chart I K O')
    (ψ : L →+* L') (y : I → L) (f : T → MvPolynomial I L) (p : Index I D → T)
    (hn : (cols (coefficients D f) p).det ≠ 0) (U : Matrix I I L')
    (hy : U.mulVec A'.y = ψ ∘ y)
    (htest : ∀ t, subst (linearInput U) (MvPolynomial.map ψ (f t)) ∈ A'.layer M)
    (u : E → I → L')
    (hu : ∀ j, ∃ c : O', (fun i => u j i - c.val * A'.y i) ∈ A'.Lambda D M)
    (mask : I → MvPolynomial σ O) (r : σ → O') (g' : E → MvPolynomial σ L')
    (hg : ∀ j, g' j = shift (O'.subtype ∘ r) (extendedProjection ψ mask (U.mulVec (u j)))) :
    ∀ j, g' j ∈ Submodule.span O' (Set.range
      (shift (O'.subtype ∘ r) ∘ (MvPolynomial.map ψ ∘ generators mask (augmented y f p)))) := by
  intro j
  rw [hg,← project_extended]
  exact projected_span _ _ _ (transported_span A' ψ y f p hn U hy htest (hu j))

end WeightedCube.NoiseFree

end

/-!
# A polynomial family of linear actions on the observation variables

If the image of a scalar test under a polynomial matrix is integral
coefficientwise in the parameter, an integral specialization preserves
its membership in the test filtration. The degree in the observation
variables never increases.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet.Action

open MvPolynomial GuardDegree Passage

variable {I σ K L : Type*} [Field K] [Field L] {O : Subring L} [Fintype I]

/-- The formal expression p(T(z)Y), with z as outer variables. -/
def applyPoly (T : Matrix I I (MvPolynomial σ K)) :
    MvPolynomial I K →+* MvPolynomial σ (MvPolynomial I K) :=
  eval₂Hom (C.comp C) (fun i => ∑ j, MvPolynomial.map C (T i j) * C (X j))

theorem degree (T : Matrix I I (MvPolynomial σ K)) (p : MvPolynomial I K) :
    Bounded p.totalDegree (applyPoly T p) := by
  have hu (i : I) : Bounded 1
      (∑ j, MvPolynomial.map C (T i j) * C (X j)) := by
    apply bounded_sum
    intro j
    have ht : Bounded 0 (MvPolynomial.map C (T i j) :
        MvPolynomial σ (MvPolynomial I K)) := by
      intro d
      rw [coeff_map,totalDegree_C]
    simpa only [zero_add] using ht.mul (bounded_C (totalDegree_X j).le)
  rw [show applyPoly T p = applyPoly T (∑ d ∈ p.support, monomial d (coeff d p))
    from congrArg (applyPoly T) p.as_sum,map_sum]
  intro a
  rw [coeff_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [applyPoly,eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod]
  have hprod := bounded_product d.support d _ hu
  have hC : Bounded 0 (C (C (coeff d p)) : MvPolynomial σ (MvPolynomial I K)) :=
    bounded_C (totalDegree_C _).le
  have h := (hC.mul hprod) a
  rw [zero_add,Nat.mul_one] at h
  exact h.trans (le_totalDegree hd)

def matrix (ι : K →+* L) (T : Matrix I I (MvPolynomial σ K)) (r : σ → L) :
    Matrix I I L := T.map (eval₂Hom ι r)

omit [Fintype I] in
theorem eval_map_C (ι : K →+* L) (r : σ → L) (y : I → L) (p : MvPolynomial σ K) :
    eval₂Hom (center ι y) (C ∘ r) (MvPolynomial.map C p) = C (eval₂Hom ι r p) := by
  rw [eval₂Hom_map_hom,map_eval₂Hom]
  apply eval₂Hom_congr _ rfl rfl
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply,center,eval₂Hom_C]

theorem applied_atom (ι : K →+* L) (r : σ → L) (y : I → L)
    (T : Matrix I I (MvPolynomial σ K)) (i : I) :
    eval₂Hom (center ι y) (C ∘ r) (applyPoly T (X i)) =
      subst (linearInput (matrix ι T r))
        (center ι ((matrix ι T r).mulVec y) (X i)) := by
  rw [applyPoly,eval₂Hom_X',map_sum,show center ι ((matrix ι T r).mulVec y) (X i) =
    C ((matrix ι T r).mulVec y i) + X i from eval₂Hom_X' _ _ _,map_add,subst_C,subst_X]
  simp only [map_mul,eval_map_C,eval₂Hom_C]
  simp only [map_mul,center,eval₂Hom_X',mul_add,
    Finset.sum_add_distrib,Matrix.mulVec,dotProduct,matrix,Matrix.map_apply,linearInput,
    map_sum]

theorem applied (ι : K →+* L) (r : σ → L) (y : I → L)
    (T : Matrix I I (MvPolynomial σ K)) (p : MvPolynomial I K) :
    eval₂Hom (center ι y) (C ∘ r) (applyPoly T p) =
      subst (linearInput (matrix ι T r))
        (center ι ((matrix ι T r).mulVec y) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [applyPoly,eval₂Hom_C,RingHom.comp_apply,center,subst_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,map_mul,hp,applied_atom]

omit [Fintype I] in
theorem eval_mem (A : Chart I K O) (r : σ → O) {M : ℕ}
    (P : MvPolynomial σ (MvPolynomial I K))
    (h : ∀ d, A.Test M (coeff d P)) :
    eval₂Hom (center A.ι A.y) (C ∘ (O.subtype ∘ r)) P ∈ A.layer M := by
  rw [P.as_sum,map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [eval₂Hom_monomial,mul_comm]
  have he : (d.prod fun i n => (C ((r i).val) : MvPolynomial I L) ^ n) =
      C ((d.prod fun i n => r i ^ n : O).val) := by
    change _ = C (O.subtype _)
    simp only [Finsupp.prod,map_prod,map_pow,Subring.subtype_apply]
  simp only [Function.comp_apply,Subring.subtype_apply]
  rw [he]
  exact A.filtration.scale _ (A.test_mem (h d))

end WeightedCube.Jet.Action

end

/-!
# Translation of an actual coefficient table

A finite family of exponent vectors is closed under taking submonomials.
Individual degree boxes are examples. The matrix of translation on this
family is polynomial, respects scalar changes, and has the additive group
law. Zeroing all but a smaller set of variables intertwines the action
with translation in the smaller set.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial

variable {α σ I A A' : Type*} [CommRing A] [CommRing A']

/-- A finite table will be indexed by I. The underlying family of
monomials is a lower set. -/
structure Positions (I α : Type*) where
  e : I → α →₀ ℕ
  inj : Function.Injective e
  lower : ∀ j d, d ≤ e j → ∃ i, e i = d

namespace Positions

variable (P : Positions I α)

def tr (r : α → A) : Matrix I I A :=
  Matrix.of fun i j => coeff (P.e i) (shift r (monomial (P.e j) 1))

theorem tr_map (φ : A →+* A') (r : α → A) :
    (P.tr r).map φ = P.tr (φ ∘ r) := by
  ext i j
  simp only [tr,Matrix.map_apply,Matrix.of_apply,← coeff_map,map_shift,map_monomial,map_one]

theorem tr_zero [DecidableEq I] : P.tr (0 : α → A) = 1 := by
  classical
  ext i j
  rw [tr,Matrix.of_apply,shift_zero,coeff_monomial,Matrix.one_apply]
  simp [P.inj.eq_iff,eq_comm]

variable [Fintype I]

def encode (x : I → A) : MvPolynomial α A :=
  ∑ i, C (x i) * monomial (P.e i) 1

theorem coeff_encode (x : I → A) (i : I) : coeff (P.e i) (P.encode x) = x i := by
  classical
  simp [encode,coeff_sum,coeff_C_mul,coeff_monomial,P.inj.eq_iff]

theorem encode_of_support (p : MvPolynomial α A)
    (hp : ∀ d ∈ p.support, ∃ i, P.e i = d) :
    P.encode (fun i => coeff (P.e i) p) = p := by
  classical
  ext d
  by_cases h : ∃ i, P.e i = d
  · obtain ⟨i,rfl⟩ := h
    exact P.coeff_encode _ i
  · have hd : d ∉ p.support := fun he => h (hp d he)
    rw [notMem_support_iff.mp hd,encode,coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul,coeff_monomial,if_neg (fun he => h ⟨i,he⟩),mul_zero]

theorem coeff_shift (x : I → A) (r : α → A) (i : I) :
    coeff (P.e i) (shift r (P.encode x)) = (P.tr r).mulVec x i := by
  simp only [encode,map_sum,map_mul,shift_C,coeff_sum,coeff_C_mul,Matrix.mulVec,
    tr,dotProduct,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype α] [Nontrivial A]

omit [Fintype I] in
theorem shift_degree (r : α → A) (d : α →₀ ℕ) (i : α) :
    degreeOf i (shift r (monomial d 1)) ≤ d i := by
  classical
  let g := fun j => (X j + C (r j) : MvPolynomial α A)
  have hg (j : α) : degreeOf i (g j) ≤ if i = j then 1 else 0 := by
    apply le_trans (degreeOf_add_le i _ _)
    rw [degreeOf_C,degreeOf_X]
    exact max_le le_rfl (Nat.zero_le _)
  rw [shift,eval₂Hom_monomial,map_one,one_mul,Finsupp.prod_fintype]
  · apply (degreeOf_prod_le _ _ _).trans
    have hp : (∑ j, degreeOf i (g j ^ d j)) ≤ ∑ j, d j * (if i = j then 1 else 0) :=
      Finset.sum_le_sum fun j _ =>
        (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg j))
    exact hp.trans (by simp [mul_ite])
  · intro j
    exact pow_zero _

theorem tr_column (r : α → A) (j : I) :
    P.encode ((P.tr r).col j) = shift r (monomial (P.e j) 1) := by
  apply P.encode_of_support
  intro d hd
  exact P.lower j d fun i => (monomial_le_degreeOf i hd).trans (shift_degree _ _ _)

theorem tr_add (r v : α → A) : P.tr (r+v) = P.tr r * P.tr v := by
  ext i j
  change coeff (P.e i) (shift (r+v) (monomial (P.e j) 1)) =
    (P.tr r).mulVec ((P.tr v).col j) i
  rw [← P.coeff_shift,P.tr_column,shift_add]

end Positions

/-- Pull an external displacement back to a tuple by filling omitted
coordinates with zero. -/
def fill (ρ : α → Option σ) (r : σ → A) (i : α) : A :=
  match ρ i with
  | none => 0
  | some j => r j

theorem map_fill (φ : A →+* A') (ρ : α → Option σ) (r : σ → A) :
    φ ∘ fill ρ r = fill ρ (φ ∘ r) := by
  funext i
  simp only [Function.comp_apply,fill]
  cases ρ i <;> simp

theorem fill_neg (ρ : α → Option σ) (r : σ → A) :
    fill ρ (-r) = -fill ρ r := by
  funext i
  simp only [Pi.neg_apply,fill]
  cases ρ i <;> simp

def restrict (ρ : α → Option σ) : MvPolynomial α A →+* MvPolynomial σ A :=
  eval₂Hom C (fill ρ X)

theorem restrict_shift (ρ : α → Option σ) (r : σ → A) (p : MvPolynomial α A) :
    restrict ρ (shift (fill ρ r) p) = shift r (restrict ρ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [shift_C,restrict,eval₂Hom_C,shift_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [restrict,shift,eval₂Hom_X',eval₂Hom_C,map_add,fill]
    cases ρ i <;> simp

namespace Positions

open NoiseFree

variable (P : Positions I α) (ρ : α → Option σ)

def mask (A : Type*) [CommRing A] (i : I) : MvPolynomial σ A :=
  restrict ρ (monomial (P.e i) 1)

theorem map_mask (φ : A →+* A') :
    (fun i => MvPolynomial.map φ (P.mask ρ A i)) = P.mask ρ A' := by
  funext i
  rw [mask,restrict,eval₂Hom_monomial,map_one,one_mul,Finsupp.prod,map_prod]
  rw [mask,restrict,eval₂Hom_monomial,map_one,one_mul,Finsupp.prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow,fill,fill]
  cases ρ j <;> simp

variable [Fintype I]

theorem project_eq (x : I → A) :
    project (P.mask ρ A) x = restrict ρ (P.encode x) := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,mask,encode,restrict,
    map_sum,map_mul,eval₂Hom_C]

variable [Fintype α] [Nontrivial A]

theorem tr_encode (r : α → A) (x : I → A) :
    P.encode ((P.tr r).mulVec x) = shift r (P.encode x) := by
  have he : P.encode ((P.tr r).mulVec x) = ∑ j, C (x j) * P.encode ((P.tr r).col j) := by
    simp only [encode,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,
      Matrix.col,Matrix.transpose_apply,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by rw [mul_comm _ (C (x j))]
  rw [he]
  simp_rw [P.tr_column]
  simp only [encode,map_sum,map_mul,shift_C]

theorem project_tr (r : σ → A) (x : I → A) :
    project (P.mask ρ A) ((P.tr (fill ρ r)).mulVec x) =
      shift r (project (P.mask ρ A) x) := by
  rw [P.project_eq,P.project_eq,P.tr_encode,restrict_shift]

theorem project_back (r : σ → A) (x : I → A) :
    project (P.mask ρ A) x =
      shift r (project (P.mask ρ A) ((P.tr (fill ρ (-r))).mulVec x)) := by
  rw [P.project_tr,shift_add,add_neg_cancel,shift_zero]

end Positions

end WeightedCube.Table

end
