import WeightedEdmonds.Local.Boxes
import WeightedEdmonds.Local.Transport

/-!
# The polynomial ring of the raw equations

The ring is K[U][v][t]. Translation of the coefficient vector acts linearly
on U and by the opposite displacement on v. We verify all substitutions on
the generators, prior to invoking covariance of the abstract test.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {σ μ K : Type} [Field K]

abbrev Coeff (σ μ K : Type) [Field K] := MvPolynomial μ (Test σ K)
abbrev Ring (σ μ K : Type) [Field K] := Polynomial (Coeff σ μ K)

def embedded : K →+* Coeff σ μ K := C.comp C

def scalar : K →+* Ring σ μ K := Polynomial.C.comp embedded

def liftLine : Polynomial K →+* Ring σ μ K :=
  Polynomial.mapRingHom embedded

def internal (i : μ) : Ring σ μ K := Polynomial.C (MvPolynomial.X i)

def noise (i : σ) : Ring σ μ K := Polynomial.C (C (MvPolynomial.X i))

def raised (r : μ → K) : μ → Ring σ μ K := scalar ∘ r

def shiftRows (r : μ → K) : Coeff σ μ K →+* Coeff σ μ K :=
  WeightedCube.shift (C ∘ (-r))

def shift (r : μ → K) : Ring σ μ K →+* Ring σ μ K :=
  Polynomial.mapRingHom (shiftRows r)

variable [Fintype σ]

def pullRows (pos : σ ↪ (μ →₀ Nat)) (r : μ → K) :
    Coeff σ μ K →+* Coeff σ μ K :=
  MvPolynomial.map (linearPull (shiftEntry pos (-r)))

def pull (pos : σ ↪ (μ →₀ Nat)) (r : μ → K) :
    Ring σ μ K →+* Ring σ μ K :=
  Polynomial.mapRingHom (pullRows pos r)

def inspect (pos : σ ↪ (μ →₀ Nat)) (P : Nat) (h : σ → Polynomial K)
    (f : Test σ K) : Ring σ μ K :=
  rawTest scalar pos internal (liftLine ∘ h) noise (Polynomial.X ^ P) f

variable (pos : σ ↪ (μ →₀ Nat)) (r : μ → K)

omit [Fintype σ] in
@[simp] theorem liftLine_C (a : K) :
    liftLine (Polynomial.C a) = (scalar a : Ring σ μ K) := by
  simp [liftLine, scalar]

omit [Fintype σ] in
@[simp] theorem liftLine_X :
    (liftLine Polynomial.X : Ring σ μ K) = Polynomial.X := by
  simp [liftLine]

@[simp] theorem pull_scalar (a : K) :
    pull pos r (scalar a) = scalar a := by
  simp [pull, pullRows, scalar, embedded]

omit [Fintype σ] in
@[simp] theorem shift_scalar (a : K) :
    shift r (scalar a) = (scalar a : Ring σ μ K) := by
  simp [shift, shiftRows, scalar, embedded]

@[simp] theorem pull_X : pull pos r Polynomial.X = Polynomial.X := by
  simp [pull]

omit [Fintype σ] in
@[simp] theorem shift_X : shift r Polynomial.X = (Polynomial.X : Ring σ μ K) := by
  simp [shift]

@[simp] theorem pull_lift (h : Polynomial K) :
    pull pos r (liftLine h) = liftLine h := by
  have he : (pull pos r).comp liftLine = liftLine := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, liftLine_C, pull_scalar]
    · rw [RingHom.comp_apply, liftLine_X, pull_X]
  exact RingHom.congr_fun he h

omit [Fintype σ] in
@[simp] theorem shift_lift (h : Polynomial K) :
    shift r (liftLine h) = (liftLine h : Ring σ μ K) := by
  have he : (shift r (σ := σ)).comp liftLine = liftLine := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, liftLine_C, shift_scalar]
    · rw [RingHom.comp_apply, liftLine_X, shift_X]
  exact RingHom.congr_fun he h

omit [Fintype σ] in
@[simp] theorem shift_noise (i : σ) :
    shift r (noise i) = noise i := by
  simp [shift, shiftRows, noise]

theorem internal_match :
    shift r ∘ internal = pull pos r ∘ internal - raised r := by
  funext i
  simp [shift, shiftRows, internal, raised, scalar, embedded, pull, pullRows,
    WeightedCube.shift]
  exact (sub_eq_add_neg _ _).symm

theorem line_match (h : σ → Polynomial K) :
    shift r ∘ (liftLine ∘ translateVec pos (Polynomial.C ∘ r) h) =
      translateVec pos (raised r) (pull pos r ∘ (liftLine ∘ h)) := by
  have he : liftLine ∘ (Polynomial.C ∘ r) = (raised r : μ → Ring σ μ K) :=
    funext fun i => liftLine_C (r i)
  have hm := map_translateVec (R := Polynomial K) (S := Ring σ μ K) liftLine pos (Polynomial.C ∘ r) h
  rw [he] at hm
  have hh : pull pos r ∘ (liftLine ∘ h) = liftLine ∘ h :=
    funext fun i => pull_lift pos r (h i)
  rw [hh]
  funext i
  simp only [Function.comp_apply, shift_lift]
  exact congrFun hm i

theorem noise_match :
    pull pos r ∘ noise = translateVec pos (-raised r) (shift r ∘ noise) := by
  have he : -(raised r : μ → Ring σ μ K) = scalar ∘ (-r) := by
    funext i
    simp [raised]
  rw [he]
  funext i
  unfold translateVec transformVec
  simp only [Function.comp_apply, shift_noise, ← map_shiftEntry]
  simp [pull, pullRows, noise, scalar, embedded, linearVars]

end WSlope.Raw

end

/-!
# The identity of normalized internal test coefficients

Starting from raw evaluations f(T(v)(h+t^P U)), first transport them under
a translation, then take any common scalar coefficient in t. This yields
the exact identity used by the covariance and complementary-cube proof.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {σ μ ι β K F : Type} [Field K] [Field F] [Fintype σ]

theorem inspect_shift (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → K) (P : Nat) (h : σ → Polynomial K) (f : Test σ K) :
    pull pos r (inspect pos P h f) =
      shift r (inspect pos P (translateVec pos (Polynomial.C ∘ r) h) f) := by
  have hc : (pull pos r).comp scalar = (shift r).comp scalar := by
    exact RingHom.ext fun x => (pull_scalar pos r x).trans (shift_scalar r x).symm
  have hx : pull pos r (Polynomial.X ^ P) = shift r (Polynomial.X ^ P) := by
    rw [map_pow, map_pow, pull_X, shift_X]
  exact rawTest_transport (R := Ring σ μ K) (S := Ring σ μ K) (K := K)
    scalar (pull pos r) (shift r) pos hd internal (liftLine ∘ h)
    (liftLine ∘ translateVec pos (Polynomial.C ∘ r) h) noise (Polynomial.X ^ P)
    (raised r) f hc (internal_match pos r) (line_match pos r h) (noise_match pos r) hx

theorem inspect_coeff (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → K) (P : Nat) (h : σ → Polynomial K) (f : Test σ K) (e : Nat) :
    pullRows pos r ((inspect pos P h f).coeff e) =
      shiftRows r ((inspect pos P (translateVec pos (Polynomial.C ∘ r) h) f).coeff e) := by
  have he := congrArg (fun p : Ring σ μ K => p.coeff e) (inspect_shift pos hd r P h f)
  change ((inspect pos P h f).map (pullRows pos r)).coeff e =
    ((inspect pos P _ f).map (shiftRows r)).coeff e at he
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at he
  exact he

def castRows (φ : K →+* F) : Coeff σ μ K →+* Coeff σ μ F :=
  MvPolynomial.map (MvPolynomial.map φ)

def castTest (φ : K →+* F) : Ring σ μ K →+* Ring σ μ F :=
  Polynomial.mapRingHom (castRows φ)

omit [Fintype σ] in
@[simp] theorem cast_scalar (φ : K →+* F) (a : K) :
    castTest φ (scalar a) = (scalar (φ a) : Ring σ μ F) := by
  simp [castTest, castRows, scalar, embedded]

omit [Fintype σ] in
@[simp] theorem cast_lift (φ : K →+* F) (h : Polynomial K) :
    castTest φ (liftLine h) = (liftLine (h.map φ) : Ring σ μ F) := by
  have he : (castTest (σ := σ) (μ := μ) φ).comp liftLine =
      liftLine.comp (Polynomial.mapRingHom φ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [castTest, castRows, liftLine, embedded]
    · simp [castTest, liftLine]
  exact RingHom.congr_fun he h

theorem cast_inspect (φ : K →+* F) (pos : σ ↪ (μ →₀ Nat))
    (P : Nat) (h : σ → Polynomial K) (f : Test σ K) :
    castTest φ (inspect pos P h f) =
      inspect pos P (fun i => (h i).map φ) (MvPolynomial.map φ f) := by
  have hc : (castTest (σ := σ) (μ := μ) φ).comp scalar = scalar.comp φ :=
    RingHom.ext (cast_scalar φ)
  have hv : castTest (σ := σ) φ ∘ (internal (μ := μ)) = internal := by
    funext i
    simp [castTest, castRows, internal]
  have hu : castTest (μ := μ) φ ∘ (noise (σ := σ)) = noise := by
    funext i
    simp [castTest, castRows, noise]
  have hh : castTest (σ := σ) (μ := μ) φ ∘ (liftLine ∘ h) =
      liftLine ∘ (fun i => (h i).map φ) :=
    funext fun i => cast_lift φ (h i)
  have hx : castTest (μ := μ) (σ := σ) φ (Polynomial.X ^ P) = Polynomial.X ^ P := by
    simp [castTest]
  have hm := rawTest_map (K := K) (R := Ring σ μ K) (S := Ring σ μ F)
    scalar (castTest φ) pos internal (liftLine ∘ h) noise (Polynomial.X ^ P) f
  have hb := rawTest_base (R := Ring σ μ F) φ scalar pos internal
    (liftLine ∘ (fun i => (h i).map φ)) noise (Polynomial.X ^ P) f
  rw [hc, hv, hh, hu, hx] at hm
  exact hm.trans hb.symm

omit [Fintype σ] in
theorem cast_bundle [Fintype β] (φ : K →+* F) (vp : β ↪ (μ →₀ Nat))
    (g : ι × β → Test σ K) (a : ι) :
    castRows φ (bundle vp g a) = bundle vp (mapTests φ g) a := by
  simp [castRows, bundle, mapTests, MvPolynomial.map_monomial]

variable [Fintype β]

/-- The rows of a formal test family are actual internal monomial
coefficients at the common order recorded for each relation. -/
def Reduced (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat)) (P : Nat)
    (h : σ → Polynomial K) (f : ι → Test σ K)
    (e : ι → Nat) (g : ι × β → Test σ K) : Prop :=
  ∀ a, bundle vp g a = (inspect pos P h (f a)).coeff (e a)

theorem cast_reduced (φ : K →+* F) (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (P : Nat) (h : σ → Polynomial K) (f : ι → Test σ K)
    (e : ι → Nat) (g : ι × β → Test σ K) (hg : Reduced pos vp P h f e g) :
    Reduced pos vp P (fun i => (h i).map φ) (mapTests φ f) e (mapTests φ g) := by
  intro a
  rw [← cast_bundle, hg a, mapTests, ← cast_inspect]
  exact (Polynomial.coeff_map (castRows φ) (e a)).symm

theorem internal_of_reduced (φ : K →+* F) (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (r : μ → F) (P : Nat) (h : σ → Polynomial K)
    (f : ι → Test σ K) (e : ι → Nat) (g : ι × β → Test σ K) (g' : ι × β → Test σ F)
    (hg : Reduced pos vp P h f e g)
    (hg' : Reduced pos vp P (translateVec pos (Polynomial.C ∘ r) (fun i => (h i).map φ))
      (mapTests φ f) e g') :
    InternalIdentity pos vp r (mapTests φ g) g' := by
  intro a
  rw [cast_reduced φ pos vp P h f e g hg a, hg' a]
  exact inspect_coeff pos hd r P _ _ _

end WSlope.Raw

end

/-!
# From one raw relation to the rows of the solver

Expanding f(T(v)Y) in the internal variables gives a list of test
polynomials in Y. Evaluation at a noisy coefficient vector and extraction
of a scalar coefficient commute with this expansion. Thus the exact input
to the line solver has precisely the raw internal coefficients used in
the complementary cube argument.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {P d : Nat} {σ μ β ι K : Type} [Field K]

def evalBundle (P : Nat) (h : σ → Polynomial K) : Coeff σ μ K →+* Ring σ μ K :=
  MvPolynomial.eval₂Hom ((Polynomial.mapRingHom C).comp (evalSlice P h)) internal

@[simp] theorem evalBundle_C (P : Nat) (h : σ → Polynomial K) (g : Test σ K) :
    evalBundle P h (C g : Coeff σ μ K) = (evalSlice P h g).map C :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem evalBundle_X (P : Nat) (h : σ → Polynomial K) (i : μ) :
    evalBundle P h (X i) = internal i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem evalBundle_scalar (P : Nat) (h : σ → Polynomial K) (a : K) :
    evalBundle P h (embedded a : Coeff σ μ K) = scalar a := by
  change evalBundle P h (C (C a) : Coeff σ μ K) = _
  rw [evalBundle_C, evalSlice, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C]
  rfl

theorem evalBundle_coordinate (P : Nat) (h : σ → Polynomial K) (x : σ) :
    evalBundle P h (C (X x) : Coeff σ μ K) =
      liftLine (h x) + Polynomial.X ^ P * noise x := by
  rw [evalBundle_C, evalSlice, MvPolynomial.eval₂Hom_X', Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_map]
  rfl

theorem evalBundle_monomial (P : Nat) (h : σ → Polynomial K) (m : μ →₀ Nat)
    (g : Test σ K) (e : Nat) :
    (evalBundle P h (monomial m g)).coeff e =
      monomial m ((evalSlice P h g).coeff e) := by
  have he : (∏ j ∈ m.support, (internal j : Ring σ μ K) ^ m j) =
      Polynomial.C (monomial m 1) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => (map_pow Polynomial.C (X j) (m j)).symm
  rw [monomial_eq, map_mul, evalBundle_C, Finsupp.prod, map_prod]
  simp only [map_pow, evalBundle_X]
  rw [he, Polynomial.coeff_mul_C, Polynomial.coeff_map, C_mul_monomial, mul_one]

variable [Fintype σ]

/-- Expand the raw relation f(T(v)Y) before any numerical substitution. -/
def symbolic (pos : σ ↪ (μ →₀ Nat)) (f : Test σ K) : Coeff σ μ K :=
  MvPolynomial.eval₂Hom embedded (translateVec pos X (C ∘ X)) f

theorem evalBundle_symbolic (pos : σ ↪ (μ →₀ Nat)) (P : Nat)
    (h : σ → Polynomial K) (f : Test σ K) :
    evalBundle P h (symbolic pos f) = inspect pos P h f := by
  unfold symbolic inspect rawTest
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · exact RingHom.ext (evalBundle_scalar P h)
  · have hm := map_translateVec (R := Coeff σ μ K) (S := Ring σ μ K)
      (evalBundle P h) pos X (C ∘ X)
    have hv : evalBundle P h ∘ (X : μ → Coeff σ μ K) = internal :=
      funext fun i => evalBundle_X P h i
    have hu : evalBundle P h ∘ (C ∘ X : σ → Coeff σ μ K) =
        (liftLine ∘ h) + (fun x => Polynomial.X ^ P * (noise x : Ring σ μ K)) :=
      funext fun x => evalBundle_coordinate P h x
    rw [hv, hu] at hm
    exact hm

variable [Fintype β]

/-- A finite expansion covering all internal monomials. -/
def Expanded (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat)) (f : ι → Test σ K)
    (tests : ι × β → Test σ K) : Prop :=
  ∀ a, bundle vp tests a = symbolic pos (f a)

theorem reduced_of_expanded (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (e : ι → Nat)
    (ht : Expanded pos vp f tests)
    (slice : Slice P σ K) (H : Table P d (σ → K)) (D : σ → Tail K) :
    Reduced pos vp P (fullSlice slice D) f e
      (exactReduced slice H D tests (fun ab => e ab.1)) := by
  intro a
  rw [← evalBundle_symbolic, ← ht a]
  unfold bundle
  rw [map_sum, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro b _
  rw [evalBundle_monomial, exactReduced_slice]

end WSlope.Raw

end

/-!
# Extracting rows of the internal expansion

A finite support cover suffices. A canonical choice is the union of the
supports of each raw symbolic expansion together with the zero exponent.
The coefficient at the zero internal exponent is the original test.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {P : Nat} {σ μ β ι K : Type} [Field K] [Fintype σ]

theorem symbolic_zero (pos : σ ↪ (μ →₀ Nat)) (f : Test σ K) :
    coeff 0 (symbolic pos f) = f := by
  change constantCoeff (symbolic pos f) = f
  have he : constantCoeff.comp (embedded (K := K) (σ := σ) (μ := μ)) = C :=
    RingHom.ext fun a => constantCoeff_C μ (C a)
  have ht := map_translateVec (R := Coeff σ μ K) (S := Test σ K) constantCoeff
    pos X (C ∘ X)
  have hv : constantCoeff ∘ (X : μ → Coeff σ μ K) = 0 := by funext i; simp
  have hh : constantCoeff ∘ (C ∘ X : σ → Coeff σ μ K) = X :=
    funext fun i => constantCoeff_C μ (X i)
  rw [hv, hh, translateVec_zero] at ht
  rw [symbolic, MvPolynomial.map_eval₂Hom, he]
  change (MvPolynomial.eval₂Hom C (constantCoeff ∘ translateVec (R := Coeff σ μ K) pos X (C ∘ X))) f = f
  rw [ht]
  exact MvPolynomial.eval₂_eta f

def extract (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (f : ι → Test σ K) (ab : ι × β) : Test σ K :=
  coeff (vp ab.2) (symbolic pos (f ab.1))

theorem expanded_of_cover [Fintype β] (pos : σ ↪ (μ →₀ Nat))
    (vp : β ↪ (μ →₀ Nat)) (f : ι → Test σ K)
    (hs : ∀ a m, m ∈ (symbolic pos (f a)).support → m ∈ Set.range vp) :
    Expanded pos vp f (extract pos vp f) := by
  intro a
  apply pack_unpack vp (symbolic pos (f a))
  intro m hm
  exact MvPolynomial.notMem_support_iff.mp (fun h => hm (hs a m h))

theorem expanded_zero [Fintype β] (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    (b : β) (hb : vp b = 0) (a : ι) : tests (a,b) = f a := by
  rw [← bundle_coeff vp tests a b, ht a, hb, symbolic_zero]

variable [Fintype ι] [DecidableEq μ]

def cover (pos : σ ↪ (μ →₀ Nat)) (f : ι → Test σ K) : Finset (μ →₀ Nat) :=
  insert 0 (Finset.univ.biUnion fun a => (symbolic pos (f a)).support)

def coverPos (pos : σ ↪ (μ →₀ Nat)) (f : ι → Test σ K) :
    {x // x ∈ cover pos f} ↪ (μ →₀ Nat) :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem cover_expands (pos : σ ↪ (μ →₀ Nat)) (f : ι → Test σ K) :
    Expanded pos (coverPos pos f) f (extract pos (coverPos pos f) f) := by
  apply expanded_of_cover
  intro a m hm
  exact ⟨⟨m, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hm⟩)⟩, rfl⟩

theorem cover_zero (pos : σ ↪ (μ →₀ Nat)) (f : ι → Test σ K) :
    ∃ b, coverPos pos f b = 0 :=
  ⟨⟨0, Finset.mem_insert_self _ _⟩, rfl⟩

end WSlope.Raw

end

/-!
# Generic response injectivity from unshifted multiaffine relations

The input consists of sparse exact polynomial relations and a nonzero
scalar coefficient of each corresponding unshifted noisy test. No
assumption about response matrices or translated kernels is needed.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {σ μ ι β K F : Type} [Field K] [Field F] [Fintype σ]

theorem cast_symbolic (φ : K →+* F) (pos : σ ↪ (μ →₀ Nat)) (f : Test σ K) :
    castRows φ (symbolic pos f) = symbolic pos (MvPolynomial.map φ f) := by
  have he : (castRows (σ := σ) (μ := μ) φ).comp embedded = embedded.comp φ := by
    apply RingHom.ext
    intro a
    simp [castRows, embedded]
  have hv : (castRows (σ := σ) φ) ∘ (X : μ → Coeff σ μ K) = X := by
    funext j
    simp [castRows]
  have hh : (castRows (μ := μ) φ) ∘ (C ∘ X : σ → Coeff σ μ K) = C ∘ X := by
    funext j
    simp [castRows]
  have hm := map_translateVec (R := Coeff σ μ K) (S := Coeff σ μ F)
    (castRows φ) pos X (C ∘ X)
  rw [hv, hh] at hm
  have hh' : (MvPolynomial.eval₂Hom (embedded (μ := μ)) (translateVec pos X (C ∘ X))).comp
      (MvPolynomial.map φ) = MvPolynomial.eval₂Hom (embedded.comp φ)
        (translateVec pos X (C ∘ X : σ → Coeff σ μ F)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  unfold symbolic
  rw [MvPolynomial.map_eval₂Hom, he]
  exact (MvPolynomial.eval₂Hom_congr rfl hm rfl).trans (RingHom.congr_fun hh' f).symm

variable [Fintype β]

theorem cast_expanded (φ : K →+* F) (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests) :
    Expanded pos vp (mapTests φ f) (mapTests φ tests) := by
  intro a
  rw [← cast_bundle, ht a, cast_symbolic]
  rfl

def components (P : Nat) (h : σ → Polynomial K) (e : ι → Nat)
    (tests : ι × β → Test σ K) (ab : ι × β) : Test σ K :=
  (evalSlice P h (tests ab)).coeff (e ab.1)

theorem components_reduced (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (P : Nat) (h : σ → Polynomial K) (e : ι → Nat)
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests) :
    Reduced pos vp P h f e (components P h e tests) := by
  intro a
  rw [← evalBundle_symbolic, ← ht a]
  unfold bundle components
  rw [map_sum, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro b _
  exact (evalBundle_monomial P h (vp b) _ (e a)).symm

/-- For any chosen ℓ slots there is a valid relation with degrees at most
one in those slots and zero in all other slots. The recorded order is
attained in the unshifted noisy evaluation. -/
def SparseRelations (P : Nat) (h : σ → Polynomial K) (e : ι → Nat)
    (f : ι → Test σ K) (ℓ : Nat) : Prop :=
  ∀ t : Fin ℓ ↪ σ, ∃ a, MvPolynomial.eval₂Hom Polynomial.C h (f a) = 0 ∧
    (evalSlice P h (f a)).coeff (e a) ≠ 0 ∧ (∀ i, degreeOf i (f a) ≤ 1) ∧
    ∀ i ∉ Set.range t, degreeOf i (f a) = 0

theorem sparse_components (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (P : Nat) (h : σ → Polynomial K) (e : ι → Nat)
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    (hb : ∃ b, vp b = 0) {ℓ : Nat} (hs : SparseRelations P h e f ℓ) :
    SparseTests (components P h e tests) ℓ := by
  obtain ⟨b,hb⟩ := hb
  intro t
  obtain ⟨a,hz,hn,ha,hv⟩ := hs t
  refine ⟨(a,b), ?_⟩
  unfold components
  rw [expanded_zero pos vp f tests ht b hb a]
  refine ⟨hn,degree_eval_zero P h (f a) (e a) hz,?_,?_⟩
  · intro m hm i
    exact (monomial_le_degreeOf i (mem_support_iff.mpr hm)).trans
      ((degree_evalSlice P h i (f a) (e a)).trans (ha i))
  · intro i hi
    obtain ⟨m,hm,hi'⟩ := (MvPolynomial.mem_vars i).mp hi
    by_contra hno
    have hl := (monomial_le_degreeOf i hm).trans (degree_evalSlice P h i (f a) (e a))
    rw [hv i hno] at hl
    exact Finsupp.mem_support_iff.mp hi' (Nat.eq_zero_of_le_zero hl)

section Generic

variable [DecidableEq σ] [Fintype μ]
variable [Algebra (WeightedCube.Params μ K) F] [IsFractionRing (WeightedCube.Params μ K) F]

/-- Main generic-response theorem. Only the exact relation conditions,
the explicit translation, and the size bound enter the proof. -/
theorem generic_good (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (hb : ∃ b, vp b = 0)
    (P : Nat) (h : σ → Polynomial K) (e : ι → Nat)
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    {ℓ : Nat} (hs : SparseRelations P h e f ℓ) (hℓ : ℓ ≤ 2 ^ Fintype.card μ)
    {g' : ι × β → Test σ F}
    (hg' : Reduced pos vp P
      (translateVec pos (Polynomial.C ∘ WeightedCube.generic μ K F)
        (fun i => (h i).map (WeightedCube.baseMap μ K F)))
      (mapTests (WeightedCube.baseMap μ K F) f) e g') :
    Good (proper pos) g' := by
  have hl := localRows_of_sparse _ (sparse_components pos vp P h e f tests ht hb hs)
  have hi := internal_of_reduced _ pos hd vp _ P h f e _ _
    (components_reduced pos vp P h e f tests ht) hg'
  exact good_of_internal pos hd vp hl hℓ hi

end Generic

end WSlope.Raw

end

/-!
# From relations at a reference vector to the full finite solver

An independent generic displacement of the internal labels makes the
coefficient columns visible. The known noisy orders at the reference are
attained after displacement and can be read by finite search. This theorem
uses the global lower bounds on the true external line. It does not take a
good-response assumption or a numerical minor as input.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {P d : Nat} {σ μ ι β K F : Type} [Field K] [Field F] [Fintype σ] [Fintype β]

def peers (ab : ι × β) : List (ι × β) := Finset.univ.toList.map (Prod.mk ab.1)

def grouped (e : ι → Nat) (ab : ι × β) : Nat := e ab.1

theorem shift_nonzero (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (r : μ → F)
    {g g' : ι × β → Test σ F} (hi : InternalIdentity pos vp r g g')
    (a : ι) (b : β) (hne : g (a,b) ≠ 0) : ∃ j, g' (a,j) ≠ 0 := by
  by_contra! hz
  have hh : bundle vp g' a = 0 := by simp [bundle, hz]
  have he := hi a
  rw [hh, map_zero] at he
  have hc := congrArg (coeff (vp b)) he
  rw [MvPolynomial.coeff_map, bundle_coeff, coeff_zero] at hc
  have hu : ∀ v, transformVec (shiftEntry pos (-r)) (transformVec (shiftEntry pos r) v) = v := by
    intro v
    simpa only [neg_neg] using shift_vector_inverse pos hd (-r) v
  have hl := congrArg (linearPull (shiftEntry pos r)) hc
  rw [linearPull_inverse _ _ hu, map_zero] at hl
  exact hne hl

theorem attained (φ : K →+* F) (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (hb : ∃ b, vp b = 0) (r : μ → F)
    (h : σ → Polynomial K) (e : ι → Nat)
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    {g' : ι × β → Test σ F}
    (hg' : Reduced pos vp P (translateVec pos (Polynomial.C ∘ r) (fun i => (h i).map φ))
      (mapTests φ f) e g')
    (a : ι) (ha : (evalSlice P h (f a)).coeff (e a) ≠ 0) :
    ∃ j, g' (a,j) ≠ 0 := by
  obtain ⟨b, hb⟩ := hb
  have hi := internal_of_reduced φ pos hd vp r P h f e _ _
    (components_reduced pos vp P h e f tests ht) hg'
  apply shift_nonzero pos hd vp r hi a b
  unfold mapTests components
  rw [expanded_zero pos vp f tests ht b hb a]
  intro hz
  apply ha
  apply MvPolynomial.map_injective φ φ.injective
  rw [hz, map_zero]

section Generic

variable [DecidableEq σ] [Fintype μ]
variable [Algebra (WeightedCube.Params μ K) F] [IsFractionRing (WeightedCube.Params μ K) F]

/-- The reference observations, shifted in the independent internal variables. -/
def genericSlice (F : Type) [Field F] [Algebra (WeightedCube.Params μ K) F]
    (pos : σ ↪ (μ →₀ Nat)) (h : σ → Polynomial K) : σ → Polynomial F :=
  translateVec pos (Polynomial.C ∘ WeightedCube.generic μ K F)
    (fun i => (h i).map (WeightedCube.baseMap μ K F))

theorem generic_certificate (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (hb : ∃ b, vp b = 0)
    (h : σ → Polynomial K) (e : ι → Nat)
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    {ℓ bound : Nat} (hs : SparseRelations P h e f ℓ) (hℓ : ℓ ≤ 2 ^ Fintype.card μ)
    (ha : ∀ a, (evalSlice P h (f a)).coeff (e a) ≠ 0)
    (he : ∀ a, e a ≤ bound)
    {slice : Slice P σ F} {H : Table P d (σ → F)} {D : σ → Tail F}
    (hh : fullSlice slice D = genericSlice F pos h)
    (hl : RawLower slice H D (mapTests (WeightedCube.baseMap μ K F) tests) (grouped e)) :
    Guards slice H D (mapTests (WeightedCube.baseMap μ K F) tests) (grouped e) peers bound ∧
      Good (proper pos) (exactReduced slice H D
        (mapTests (WeightedCube.baseMap μ K F) tests) (grouped e)) := by
  let φ := WeightedCube.baseMap μ K F
  have hg := reduced_of_expanded pos vp (mapTests φ f) (mapTests φ tests) e
    (cast_expanded φ pos vp f tests ht) slice H D
  rw [hh] at hg
  refine ⟨⟨hl, fun ab => he ab.1, ?_, ?_⟩, generic_good pos hd vp hb P h e f tests ht hs hℓ hg⟩
  · intro ab j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    rfl
  · intro ab
    obtain ⟨i,hi⟩ := attained φ pos hd vp hb (WeightedCube.generic μ K F) h e f tests ht
      hg ab.1 (ha ab.1)
    exact ⟨(ab.1,i), List.mem_map.mpr ⟨i,by simp,rfl⟩, hi⟩

end Generic

end WSlope.Raw

end

/-!
# The concrete bounded-degree box and automatically selected test rows

The coordinates are exponent functions with each value in {0,...,d}.
Observing a proper row means that at least one exponent is zero. The full
solver uses the canonical support cover of the raw equations, so there is
no additional promise about a precomputed list of internal coefficients.
-/

noncomputable section

namespace WSlope

abbrev Exponents (μ : Type) (d : Nat) := μ → Fin (d+1)

variable {μ ι K F : Type} [Fintype μ] {d P : Nat}

def box (μ : Type) [Fintype μ] (d : Nat) : Exponents μ d ↪ (μ →₀ Nat) where
  toFun u := Finsupp.equivFunOnFinite.symm (fun i => (u i).val)
  inj' := by
    intro u v h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    exact funext fun i => Fin.ext (congrFun he i)

@[simp] theorem box_apply (u : Exponents μ d) (i : μ) :
    box μ d u i = (u i).val := Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem box_range (m : μ →₀ Nat) :
    m ∈ Set.range (box μ d) ↔ ∀ i, m i ≤ d := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact Nat.le_of_lt_succ (u i).isLt
  · intro h
    let u : Exponents μ d := fun i => ⟨m i, Nat.lt_succ_of_le (h i)⟩
    exact ⟨u, Finsupp.ext fun i => box_apply u i⟩

theorem box_downClosed : DownClosed (box μ d) :=
  downClosed_box _ d box_range

instance proper_box_decidable : DecidablePred (proper (box μ d)) := by
  intro x
  unfold proper
  infer_instance

theorem box_card [DecidableEq μ] :
    Fintype.card (Exponents μ d) = (d+1) ^ Fintype.card μ := by
  change Fintype.card (μ → Fin (d+1)) = _
  rw [Fintype.card_fun, Fintype.card_fin]

namespace Raw

variable [DecidableEq μ] [Field K] [Field F] [Fintype ι] [DecidableEq ι] [DecidableEq F]
variable [Algebra (WeightedCube.Params μ K) F] [IsFractionRing (WeightedCube.Params μ K) F]

def boxTests (f : ι → Test (Exponents μ d) K) :=
  extract (box μ d) (coverPos (box μ d) f) f

end Raw

end WSlope

end

/-!
# Sparse coefficient states of a family of polynomials

The scalar precision index is an element of Fin P. For each such index the
hypothetical full table contains one coefficient for every bounded-degree
monomial. Only coefficients involving at most s labels are stored.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

abbrev Full (P d : Nat) (μ K : Type) := Fin P → Exponents μ d → K

variable {P d : Nat} {μ K : Type} [Fintype μ]

def supp (a : Exponents μ d) : Finset μ :=
  Finset.univ.filter (fun i => a i ≠ 0)

abbrev SparseIndex (s d : Nat) (μ : Type) [Fintype μ] :=
  {a : Exponents μ d // (supp a).card ≤ s}

abbrev Sparse (P s d : Nat) (μ K : Type) [Fintype μ] :=
  Fin P → SparseIndex s d μ → K

def observe (s : Nat) (A : Full P d μ K) : Sparse P s d μ K :=
  fun b a => A b a.val

def coefficients [CommRing K] (d : Nat) (c : μ → K)
    (F : Fin P → MvPolynomial μ K) : Full P d μ K :=
  fun b a => coeff (box μ d a) (WeightedCube.shift c (F b))

def snapshot [CommRing K] (s d : Nat) (c : μ → K)
    (F : Fin P → MvPolynomial μ K) : Sparse P s d μ K :=
  observe s (coefficients d c F)

@[simp] theorem supp_mem (a : Exponents μ d) (i : μ) :
    i ∈ supp a ↔ a i ≠ 0 := by simp [supp]

@[simp] theorem supp_zero : supp (0 : Exponents μ d) = ∅ := by simp [supp]

def zeroIndex (s d : Nat) (μ : Type) [Fintype μ] : SparseIndex s d μ :=
  ⟨0, by simp⟩

end WSlope.Global

end
