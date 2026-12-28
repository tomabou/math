import WeightedEdmonds.Cube.Translation

/-!
# Exact encoding of the residue matrix

Noise columns encode distinct pairs of exponents. In each such pair the
outer noise exponent is nonzero. This makes coefficient sampling a left
inverse of row decoding. A normalized matrix then gives an interpolation
identity for every linear combination of its input rows.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor Lift

variable {σ E J N A A' : Type*} [CommRing A] [CommRing A']
    {S : Finset (σ →₀ ℕ)}

structure Slots (σ E N : Type*) where
  w : N → E →₀ ℕ
  z : N → σ →₀ ℕ
  nonzero : ∀ n, w n ≠ 0
  unique : ∀ m n, w m = w n → z m = z n → m = n

namespace Slots

variable (U : Slots σ E N)

def basis (A : Type*) [CommRing A] (n : N) : MvPolynomial E (MvPolynomial σ A) :=
  monomial (U.w n) (monomial (U.z n) 1)

theorem mapped_basis (φ : A →+* A') :
    mapped φ (U.basis A) = U.basis A' := by
  funext n
  simp only [mapped,basis,map_monomial,map_one]

def sample (c : S ⊕ N) (p : MvPolynomial E (MvPolynomial σ A)) : A :=
  match c with
  | .inl d => coeff d.val (coeff 0 p)
  | .inr n => coeff (U.z n) (coeff (U.w n) p)

theorem sample_sum (c : S ⊕ N) (s : Finset J)
    (f : J → MvPolynomial E (MvPolynomial σ A)) :
    U.sample c (∑ i ∈ s, f i) = ∑ i ∈ s, U.sample c (f i) := by
  cases c <;> simp only [sample,coeff_sum]

theorem sample_map (c : S ⊕ N) (φ : A →+* A')
    (p : MvPolynomial E (MvPolynomial σ A)) :
    U.sample c (MvPolynomial.map (MvPolynomial.map φ) p) = φ (U.sample c p) := by
  cases c <;> simp only [sample,coeff_map]

theorem sample_scale (c : S ⊕ N) (a : A) (p : MvPolynomial E (MvPolynomial σ A)) :
    U.sample c (C (C a) * p) = a * U.sample c p := by
  cases c <;> simp only [sample,coeff_C_mul]

variable [Fintype N]

theorem constant_unpack (M : Matrix J (S ⊕ N) A) (j : J) :
    coeff 0 (unpack (U.basis A) M j) = ordinary M j := by
  classical
  rw [unpack,coeff_add,coeff_zero_C,coeff_sum]
  suffices h : (∑ n, coeff 0 (C (C (M j (.inr n))) * U.basis A n)) = 0 by
    rw [h,add_zero]
  apply Finset.sum_eq_zero
  intro n _
  rw [coeff_C_mul,basis,coeff_monomial,if_neg (U.nonzero n),mul_zero]

theorem sample_unpack (M : Matrix J (S ⊕ N) A) (j : J) (c : S ⊕ N) :
    U.sample c (unpack (U.basis A) M j) = M j c := by
  classical
  cases c with
  | inl d =>
    rw [sample,U.constant_unpack,coeff_ordinary,dif_pos d.property]
  | inr n =>
    rw [sample,unpack,coeff_add,coeff_C,if_neg (Ne.symm (U.nonzero n)),zero_add,
      coeff_sum,coeff_sum,Finset.sum_eq_single n]
    · rw [coeff_C_mul,basis,coeff_monomial,if_pos rfl,coeff_C_mul,coeff_monomial,
        if_pos rfl,mul_one]
    · intro m _ h
      rw [coeff_C_mul,basis,coeff_monomial]
      split
      · next hw =>
        have hz : U.z m ≠ U.z n := fun he => h (U.unique m n hw he)
        rw [coeff_C_mul,coeff_monomial,if_neg hz,mul_zero]
      · rw [mul_zero,coeff_zero]
    · simp

variable [Fintype J]

/-- Reconstruction from the chosen pivot coefficients. -/
def interpolate (p : J → S ⊕ N) (D : Matrix J (S ⊕ N) A)
    (q : MvPolynomial E (MvPolynomial σ A)) : MvPolynomial E (MvPolynomial σ A) :=
  ∑ j, C (C (U.sample (p j) q)) * unpack (U.basis A) D j

theorem interpolate_sum {T : Type*} (p : J → S ⊕ N) (D : Matrix J (S ⊕ N) A)
    (t : Finset T) (f : T → MvPolynomial E (MvPolynomial σ A)) :
    U.interpolate p D (∑ i ∈ t, f i) = ∑ i ∈ t, U.interpolate p D (f i) := by
  simp only [interpolate,sample_sum,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem interpolate_scale (p : J → S ⊕ N) (D : Matrix J (S ⊕ N) A)
    (a : A) (q : MvPolynomial E (MvPolynomial σ A)) :
    U.interpolate p D (C (C a) * q) = C (C a) * U.interpolate p D q := by
  simp only [interpolate,sample_scale,map_mul,mul_assoc,Finset.mul_sum]

theorem interpolate_map (p : J → S ⊕ N) (D : Matrix J (S ⊕ N) A)
    (φ : A →+* A') (q : MvPolynomial E (MvPolynomial σ A)) :
    MvPolynomial.map (MvPolynomial.map φ) (U.interpolate p D q) =
      U.interpolate p (D.map φ) (MvPolynomial.map (MvPolynomial.map φ) q) := by
  simp only [interpolate,map_sum,map_mul,map_C,map_unpack,mapped_basis,sample_map]

theorem interpolate_raw (p : J → S ⊕ N) (M D : Matrix J (S ⊕ N) A)
    (h : cols M p * D = M) (j : J) :
    U.interpolate p D (unpack (U.basis A) M j) = unpack (U.basis A) M j := by
  simp only [interpolate,sample_unpack]
  have he := unpack_mul (U.basis A) (cols M p) D j
  rw [h] at he
  exact he.symm

end Slots

end WeightedCube.NoiseFree

end

/-!
# Recovery of every bounded-degree witness from a normalized matrix

All monomial tests through the prescribed degree occur as input rows.
A pivot interpolation identity therefore holds for every test. As this
identity is integral, it descends to the residue matrix and recovers the
entire abstract noise-independent subspace.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift Passage

variable {σ E J N K L : Type*} [Field K] [Field L] {O : Subring L}
    {S : Finset (σ →₀ ℕ)} [Fintype J] [Fintype N] (U : Slots σ E N)

def Complete (M : Matrix J (S ⊕ N) L) (s : L) (g : E → MvPolynomial σ L) (B : ℕ) : Prop :=
  ∀ a : E →₀ ℕ, size a ≤ B →
    ∃ j, unpack (U.basis L) M j = evaluate s g (monomial a 1)

variable {M : Matrix J (S ⊕ N) L} {s : L} {g : E → MvPolynomial σ L} {B : ℕ}

theorem interpolate_evaluate (p : J → S ⊕ N) (D : Matrix J (S ⊕ N) L)
    (h : cols M p * D = M) (hc : U.Complete M s g B)
    (f : MvPolynomial E L) (hf : f.totalDegree ≤ B) :
    U.interpolate p D (evaluate s g f) = evaluate s g f := by
  rw [f.as_sum,map_sum,U.interpolate_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨j,hj⟩ := hc a ((le_totalDegree ha).trans hf)
  have he : monomial a (coeff a f) = C (coeff a f) * monomial a 1 := by
    rw [C_mul_monomial,mul_one]
  have hC : evaluate s g (C (coeff a f)) = C (C (coeff a f)) := eval₂Hom_C _ _ _
  rw [he,map_mul,hC,U.interpolate_scale,← hj,U.interpolate_raw p M D h]

theorem member_of_interpolation {R : J → Row σ K N} (hS : Covers S R)
    (p : J → S ⊕ N) (w : MvPolynomial σ K)
    (h : U.interpolate p (codeMatrix S R) (C w) = C w) : w ∈ noiseFree R := by
  classical
  let c := fun j => U.sample (p j) (C w)
  have hc : ∑ j, c j • R j = (w,0) := by
    apply Prod.ext
    · have he := congrArg (fun P => coeff 0 P) h
      simp only [interpolate,coeff_sum,coeff_C_mul,constant_unpack,ordinary_code hS,
        coeff_zero_C] at he
      simp only [Prod.fst_sum,Prod.smul_fst,smul_eq_C_mul]
      exact he
    · funext n
      have he := congrArg (U.sample (.inr n : S ⊕ N)) h
      simp only [interpolate,sample_sum,sample_scale,sample_unpack] at he
      have hz : U.sample (.inr n : S ⊕ N) (C w) = 0 := by
        rw [sample,coeff_C,if_neg (Ne.symm (U.nonzero n)),coeff_zero]
      rw [hz] at he
      simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Pi.zero_apply]
      exact he
  exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c,hc⟩

variable [DecidableEq J] {π : O →+* K} {R : J → Row σ K N}

/-- A full encoded matrix contains the entire residue space. -/
theorem space_le (hm : Represents O.subtype π M R)
    (hc : U.Complete M s g B) : space π s g B ≤ noiseFree R := by
  classical
  obtain ⟨hS,p,D,hn,he⟩ := hm
  have hD : cols M p * D.map O.subtype = M := by
    rw [hn.2,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn.1),
      Matrix.one_mul]
  apply Submodule.span_le.mpr
  rintro w ⟨f,hf,P,hP,hr⟩
  have hi : U.interpolate p D P = P := by
    apply MvPolynomial.map_injective _ (MvPolynomial.map_injective _ O.subtype_injective)
    rw [U.interpolate_map,hP,U.interpolate_evaluate _ _ hD hc f hf]
  have hred := congrArg (MvPolynomial.map (MvPolynomial.map π)) hi
  rw [U.interpolate_map,he,hr] at hred
  exact U.member_of_interpolation hS p w hred

end WeightedCube.NoiseFree.Slots

end

/-!
# Orbit criterion for pulling back the test lattice

The input is a polynomial linear family T(z) acting on the coefficient
tuple. The shifted chart has orbit obtained by translating the parameter.
The source orbit has integral coefficients on every scalar test integral
at the source. Under these assumptions the backward action sends each
element of the source filtration to the target filtration, also after
an extension of valued coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet.Action

open MvPolynomial

variable {I σ K L L' : Type*} [Field K] [Field L] [Field L']
    {O : Subring L} {O' : Subring L'}

theorem integral_shift (ψ : L →+* L') (κ : O →+* O')
    (hκ : ∀ a, (κ a : L') = ψ (a : L)) (r : σ → O')
    {p : MvPolynomial σ L} (hp : ∀ d, coeff d p ∈ O) (a : σ →₀ ℕ) :
    coeff a (shift (O'.subtype ∘ r) (MvPolynomial.map ψ p)) ∈ O' := by
  let q : MvPolynomial σ O' := ∑ d ∈ p.support, monomial d (κ ⟨coeff d p,hp d⟩)
  have hq : MvPolynomial.map O'.subtype q = MvPolynomial.map ψ p := by
    unfold q
    rw [map_sum]
    simp only [map_monomial,Subring.subtype_apply,hκ]
    conv_rhs => rw [p.as_sum,map_sum]
    simp only [map_monomial]
  rw [← hq,← map_shift,coeff_map]
  exact (coeff a (shift r q)).2

theorem center_map (ι : K →+* L) (ψ : L →+* L') (y : I → L)
    (p : MvPolynomial I K) :
    MvPolynomial.map ψ (center ι y p) = center (ψ.comp ι) (ψ ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [center,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp only [center,eval₂Hom_X',map_add,map_C,map_X,Function.comp_apply]

variable [Fintype I]

def orbit (A : Chart I K O) (T : Matrix I I (MvPolynomial σ K)) :
    I → MvPolynomial σ L :=
  fun i => ∑ j, MvPolynomial.map A.ι (T i j) * C (A.y j)

def observation (A : Chart I K O) (T : Matrix I I (MvPolynomial σ K)) :
    MvPolynomial I K →+* MvPolynomial σ L :=
  eval₂Hom (C.comp A.ι) (orbit A T)

def Stable (A : Chart I K O) (T : Matrix I I (MvPolynomial σ K)) (M : ℕ) : Prop :=
  ∀ p, A.Test M p → ∀ d, coeff d (observation A T p) ∈ O

theorem observation_poly (A : Chart I K O) (T : Matrix I I (MvPolynomial σ K))
    (p : MvPolynomial I K) :
    MvPolynomial.map (eval₂Hom A.ι A.y) (applyPoly T p) = observation A T p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [applyPoly,observation,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    have he : (eval₂Hom A.ι A.y).comp (C : K →+* MvPolynomial I K) = A.ι := by
      apply RingHom.ext
      intro a
      exact eval₂Hom_C _ _ _
    simp only [applyPoly,observation,eval₂Hom_X',map_mul,map_sum,map_C,map_map,he,orbit]

variable {A : Chart I K O} {A' : Chart I K O'} {T : Matrix I I (MvPolynomial σ K)}
    {M : ℕ}

theorem stable_shift (ψ : L →+* L') (hι : A'.ι = ψ.comp A.ι)
    (r : σ → O') (ho : ∀ i, orbit A' T i =
      shift (O'.subtype ∘ r) (MvPolynomial.map ψ (orbit A T i)))
    (p : MvPolynomial I K) :
    observation A' T p = shift (O'.subtype ∘ r) (MvPolynomial.map ψ (observation A T p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [observation,eval₂Hom_C,RingHom.comp_apply,map_C,shift_C,hι]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [observation,eval₂Hom_X',ho]

theorem stable_tests (ψ : L →+* L') (κ : O →+* O')
    (hκ : ∀ a, (κ a : L') = ψ (a : L)) (hι : A'.ι = ψ.comp A.ι)
    (r : σ → O') (ho : ∀ i, orbit A' T i =
      shift (O'.subtype ∘ r) (MvPolynomial.map ψ (orbit A T i)))
    (hs : Stable A T M) {p : MvPolynomial I K} (hp : A.Test M p)
    (d : σ →₀ ℕ) : A'.Test M (coeff d (applyPoly T p)) := by
  refine ⟨(degree T p d).trans hp.1,?_⟩
  rw [← coeff_map,observation_poly,stable_shift ψ hι r ho]
  exact integral_shift ψ κ hκ r (hs p hp) d

theorem pullback (ψ : L →+* L') (κ : O →+* O')
    (hκ : ∀ a, (κ a : L') = ψ (a : L)) (hι : A'.ι = ψ.comp A.ι)
    (r : σ → O') (ho : ∀ i, orbit A' T i =
      shift (O'.subtype ∘ r) (MvPolynomial.map ψ (orbit A T i)))
    (hs : Stable A T M)
    (hy : (matrix A'.ι T (O'.subtype ∘ (-r))).mulVec A'.y = ψ ∘ A.y)
    {f : MvPolynomial I L} (hf : f ∈ A.layer M) :
    subst (linearInput (matrix A'.ι T (O'.subtype ∘ (-r)))) (MvPolynomial.map ψ f)
      ∈ A'.layer M := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,hp,rfl⟩ := hf
    have h := eval_mem A' (-r) (applyPoly T p) (stable_tests ψ κ hκ hι r ho hs hp)
    rw [applied,hy] at h
    rw [center_map,← hι]
    exact h
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add,map_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    rw [Subring.smul_def,smul_eq_C_mul,map_mul,map_C,map_mul,subst_C,← hκ]
    exact A'.filtration.scale (κ a) hf

end WeightedCube.Jet.Action

end

/-!
# Extending coefficients in the finite residue description

The two scalar embeddings respect the integral ring and its residue map.
The normalized pivot identity survives the extension. A residue with
zero noise in the extended row span descends by applying linear
functionals to its coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor Lift Passage

variable {σ E J N K F L L' : Type*} [Field K] [Field F] [Field L] [Field L']
    {O : Subring L} {O' : Subring L'} {S : Finset (σ →₀ ℕ)}

def extendRow (φ : K →+* F) (r : Row σ K N) : Row σ F N :=
  (MvPolynomial.map φ r.1,φ ∘ r.2)

theorem extend_cover (φ : K →+* F) {R : J → Row σ K N} (h : Covers S R) :
    Covers S (extendRow φ ∘ R) := by
  intro j d hd
  simp only [Function.comp_apply,extendRow,coeff_map,h _ _ hd,map_zero]

theorem extend_code (φ : K →+* F) (R : J → Row σ K N) :
    codeMatrix S (extendRow φ ∘ R) = (codeMatrix S R).map φ := by
  ext j c
  cases c with
  | inl d => exact coeff_map _ _ _
  | inr n => rfl

variable [Fintype J]

theorem descend (φ : K →+* F) (R : J → Row σ K N)
    (q : MvPolynomial σ F) (hq : q ∈ noiseFree (extendRow φ ∘ R)) :
    q ∈ Submodule.span F
      (MvPolynomial.map φ '' (noiseFree R : Set (MvPolynomial σ K))) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (show (q,0) ∈ Submodule.span F (Set.range (extendRow φ ∘ R)) from hq)
  apply projected_mem_span
  intro l hl
  have h : ∑ j, l (c j) • R j = (projectCoeffs l q,0) := by
    apply Prod.ext
    · ext d
      have he := congrArg (fun p => l (coeff d p)) (congrArg Prod.fst hc)
      simp only [Prod.fst_sum,Prod.smul_fst,coeff_sum,coeff_smul,smul_eq_mul,extendRow,
        Function.comp_apply,coeff_map,map_sum] at he
      simp_rw [mul_comm (c _) (φ _),hl] at he
      simp only [Prod.fst_sum,Prod.smul_fst,coeff_sum,coeff_smul,smul_eq_mul,coeff_project]
      simpa only [mul_comm] using he
    · funext n
      have he := congrArg l (congrFun (congrArg Prod.snd hc) n)
      simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        extendRow,Function.comp_apply,Pi.zero_apply,map_zero,map_sum] at he
      simp_rw [mul_comm (c _) (φ _),hl] at he
      simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Pi.zero_apply]
      simpa only [mul_comm] using he
  exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun j => l (c j),h⟩

omit [Fintype J] in
theorem map_evaluate (ψ : L →+* L') (s : L) (g : E → MvPolynomial σ L)
    (f : MvPolynomial E L) :
    MvPolynomial.map (MvPolynomial.map ψ) (evaluate s g f) =
      evaluate (ψ s) (MvPolynomial.map ψ ∘ g) (MvPolynomial.map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [evaluate,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    simp only [evaluate,eval₂Hom_X',map_add,map_mul,map_C,map_X,Function.comp_apply]

variable {π : O →+* K} {π' : O' →+* F} {M : Matrix J (S ⊕ N) L}
    {R : J → Row σ K N} {s : L} {g : E → MvPolynomial σ L} {B : ℕ}

omit [Fintype J] in
theorem Slots.Complete.extend [Fintype N] {U : Slots σ E N}
    (hc : U.Complete M s g B) (ψ : L →+* L') :
    U.Complete (M.map ψ) (ψ s) (MvPolynomial.map ψ ∘ g) B := by
  intro a ha
  obtain ⟨j,hj⟩ := hc a ha
  refine ⟨j,?_⟩
  have he := congrArg (MvPolynomial.map (MvPolynomial.map ψ)) hj
  rw [map_unpack,U.mapped_basis,map_evaluate,map_monomial,map_one] at he
  exact he

variable [DecidableEq J]

theorem extend_representatives [Fintype N] (φ : K →+* F) (ψ : L →+* L')
    (κ : O →+* O') (hκ : ∀ a, (κ a : L') = ψ (a : L)) (hφ : ∀ a, π' (κ a) = φ (π a))
    (hm : Represents O.subtype π M R) :
    Represents O'.subtype π' (M.map ψ) (extendRow φ ∘ R) := by
  obtain ⟨hS,p,D,hn,he⟩ := hm
  have hdet : (cols (M.map ψ) p).det ≠ 0 := by
    change (ψ.mapMatrix (cols M p)).det ≠ 0
    rw [← ψ.map_det]
    intro hz
    exact hn.1 (ψ.injective (hz.trans (map_zero _).symm))
  refine ⟨extend_cover φ hS,p,D.map κ,⟨hdet,?_⟩,?_⟩
  · have hD : cols M p * D.map O.subtype = M := by
      rw [hn.2,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn.1),
        Matrix.one_mul]
    have hm' : cols (M.map ψ) p * (D.map κ).map O'.subtype = M.map ψ := by
      have hd : (D.map κ).map O'.subtype = (D.map O.subtype).map ψ := by
        ext i j
        exact hκ (D i j)
      rw [hd]
      ext i j
      have hj := congrArg ψ (congrArg (fun A => A i j) hD)
      simpa only [Matrix.mul_apply,map_sum,map_mul,Matrix.map_apply,cols,
        Matrix.submatrix_apply,id_eq] using hj
    have hr := congrArg (fun A => (cols (M.map ψ) p)⁻¹ * A) hm'
    dsimp only at hr
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mul] at hr
    exact hr
  · rw [extend_code,← he]
    ext i j
    exact hφ (D i j)

end WeightedCube.NoiseFree

end

/-!
# Polynomial action identities for the coefficient table

The universal matrix family is obtained by translating the monomial
basis by independent internal displacements. Its backward value is the
inverse of the forward value. The orbit at a displaced center coincides
with the original orbit with translated parameters.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial Jet Jet.Action

variable {α σ I K L L' A A' : Type*} [Field K] [Field L] [Field L']
    [CommRing A] [CommRing A'] {O : Subring L} {O' : Subring L'}

theorem map_vector [Fintype I] (φ : A →+* A') (M : Matrix I I A) (x : I → A) :
    φ ∘ M.mulVec x = (M.map φ).mulVec (φ ∘ x) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Function.comp_apply,map_sum,map_mul,Matrix.map_apply]

namespace Positions

variable (P : Positions I α) (ρ : α → Option σ)

def family (A : Type*) [CommRing A] : Matrix I I (MvPolynomial σ A) :=
  P.tr (fill ρ X)

theorem matrix_eq (ι : K →+* L) (r : σ → L) :
    matrix ι (P.family ρ K) r = P.tr (fill ρ r) := by
  rw [matrix,family,P.tr_map,map_fill]
  have he : eval₂Hom ι r ∘ X = r := funext fun i => eval₂Hom_X' _ _ _
  rw [he]

theorem family_map (φ : A →+* A') :
    (P.family ρ A).map (MvPolynomial.map φ) = P.family ρ A' := by
  rw [family,P.tr_map,map_fill]
  have he : MvPolynomial.map φ ∘ X = (X : σ → MvPolynomial σ A') := funext fun i => MvPolynomial.map_X φ i
  rw [he]
  rfl

variable [Fintype I]

theorem orbit_eq (A : Chart I K O) :
    orbit A (P.family ρ K) = (P.family ρ L).mulVec (C ∘ A.y) := by
  rw [← P.family_map ρ A.ι]
  rfl

variable [Fintype α]

theorem family_shift [Nontrivial A] (r : σ → A) :
    (P.family ρ A).map (shift r) =
      P.family ρ A * (P.tr (fill ρ r)).map C := by
  rw [family,P.tr_map,P.tr_map,map_fill,map_fill,← P.tr_add]
  congr 1
  funext i
  simp only [Function.comp_apply,Pi.add_apply,fill]
  cases ρ i <;> simp [shift]

theorem orbit_compatibility (A : Chart I K O) (A' : Chart I K O') (ψ : L →+* L')
    (r : σ → L') (hy : A'.y = (P.tr (fill ρ r)).mulVec (ψ ∘ A.y)) (i : I) :
    orbit A' (P.family ρ K) i =
      shift r (MvPolynomial.map ψ (orbit A (P.family ρ K) i)) := by
  have hr : shift r ∘ (MvPolynomial.map ψ ∘ (C ∘ A.y)) = C ∘ (ψ ∘ A.y) := by
    funext j
    simp only [Function.comp_apply,map_C,shift_C]
  rw [P.orbit_eq,P.orbit_eq,hy]
  change _ = (shift r ∘ (MvPolynomial.map ψ ∘
    (P.family ρ L).mulVec (C ∘ A.y))) i
  rw [map_vector,map_vector,map_vector,P.family_map,P.family_shift,hr,
    Matrix.mulVec_mulVec]

theorem backward (A : Chart I K O) (A' : Chart I K O') (ψ : L →+* L')
    (r : σ → O') (hy : A'.y = (P.tr (fill ρ (O'.subtype ∘ r))).mulVec (ψ ∘ A.y)) :
    (matrix A'.ι (P.family ρ K) (O'.subtype ∘ (-r))).mulVec A'.y = ψ ∘ A.y := by
  classical
  have he : O'.subtype ∘ (-r) = -(O'.subtype ∘ r) :=
    funext fun i => map_neg _ _
  rw [P.matrix_eq,hy,he,fill_neg,Matrix.mulVec_mulVec,← P.tr_add,neg_add_cancel,
    P.tr_zero,Matrix.one_mulVec]

theorem transport_tests (A : Chart I K O) (A' : Chart I K O')
    (ψ : L →+* L') (κ : O →+* O') (hκ : ∀ a, (κ a : L') = ψ (a : L))
    (hι : A'.ι = ψ.comp A.ι) (r : σ → O')
    (hy : A'.y = (P.tr (fill ρ (O'.subtype ∘ r))).mulVec (ψ ∘ A.y))
    {M : ℕ} (hs : Stable A (P.family ρ K) M)
    {f : MvPolynomial I L} (hf : f ∈ A.layer M) :
    subst (linearInput (P.tr (fill ρ (-(O'.subtype ∘ r))))) (MvPolynomial.map ψ f)
      ∈ A'.layer M := by
  have hh := pullback ψ κ hκ hι r (P.orbit_compatibility ρ A A' ψ _ hy) hs
    (P.backward ρ A A' ψ r hy) hf
  have he : O'.subtype ∘ (-r) = -(O'.subtype ∘ r) :=
    funext fun i => map_neg _ _
  rwa [P.matrix_eq,he] at hh

end Positions

end WeightedCube.Table

end

/-!
# The second cube via transported generators

For the shifted matrix it suffices that every raw test uses a list of
generators lying in the integral span of the translated original list.
For the original matrix it suffices to contain each input monomial row.
The proof then derives the required scalar-extension covariance of the
noise-free subspace and applies the valuation guard.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor Lift Jet

variable {σ E E' I J N K F F' L L' : Type*} [Field K] [Field F] [Field F']
    [Field L] [Field L'] {O : Subring L} {O' : Subring L'}
    [Algebra (Params σ F) F'] [IsFractionRing (Params σ F) F']
    [Fintype E] [Fintype J] [DecidableEq J] [Fintype N]
    {S : Finset (σ →₀ ℕ)} {s : L} {B : ℕ}
    {π : O →+* F} {π' : O' →+* F'}
    {M₀ : Matrix J (S ⊕ N) L} {R₀ : J → Row σ F N}
    {M' : Matrix J (S ⊕ N) L'} {R' : J → Row σ F' N}
    {g : E → MvPolynomial σ L} {g' : E' → MvPolynomial σ L'}

omit [IsFractionRing (Params σ F) F'] in
theorem covariance (ψ : L →+* L') (κ : O →+* O')
    (hκ : ∀ a, (κ a : L') = ψ (a : L))
    (hπ : ∀ a, π' (κ a) = baseMap σ F F' (π a)) (hsurj : Function.Surjective π')
    (r : σ → O') (hr : π' ∘ r = generic σ F F')
    (hm : Represents O.subtype π M₀ R₀) (hm' : Represents O'.subtype π' M' R')
    (U : Slots σ E N) (hc : U.Complete M₀ s g B)
    (η : N → MvPolynomial E' (MvPolynomial σ O'))
    (hrow : ∀ j, Achievable (ψ s) g' B (unpack (mapped O'.subtype η) M' j))
    (hgen : ∀ j, g' j ∈ Submodule.span O'
      (Set.range (shift (O'.subtype ∘ r) ∘ (MvPolynomial.map ψ ∘ g)))) :
    Covariant (noiseFree R₀) (noiseFree R') := by
  intro p hp
  have h1 : p ∈ space π' (ψ s) g' B :=
    Submodule.subset_span (matrix_witness hsurj hm' η hrow p hp)
  have h2 := le_of_span π' (ψ s) _ g' hgen B h1
  have h3 := shift_back r h2
  have h4 := extend_representatives (baseMap σ F F') ψ κ hκ hπ hm
  have h5 := U.space_le h4 (hc.extend ψ) h3
  refine ⟨_,descend (baseMap σ F F') R₀ _ h5,?_⟩
  rw [hr,shift_add,add_neg_cancel,shift_zero]

variable [Fintype σ] [Fintype I]

/-- With the two raw matrices given, this criterion assumes no
noise-free dimension, covariance, or projection rank. -/
theorem transported_second_cube {Γ : Type*} [LinearOrder Γ]
    {ν : L → Γ} {ν' : L' → Γ}
    (G : Gauss I K O) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x) (hsurj : Function.Surjective π)
    {D M R : ℕ} (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hs : ∀ S : Set I, R < Nat.card S → ∃ p, G.Relation S p)
    (mask : I → MvPolynomial σ O) (u : E → I → L)
    (hu : ∀ j, ∃ a : L, (fun i => u j i - a * G.y i) ∈ G.chart.Lambda D M)
    (hν : Compares O.subtype ν) (hm : Represents O.subtype π M₀ R₀)
    (U : Slots σ E N) (hc : U.Complete M₀ (G.ι G.s) (generators mask u) B)
    (ha : ∀ j, Achievable (G.ι G.s) (generators mask u) B (unpack (U.basis L) M₀ j))
    (hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x) (hsurj' : Function.Surjective π')
    (hν' : Compares O'.subtype ν') (hm' : Represents O'.subtype π' M' R')
    (ψ : L →+* L') (κ : O →+* O')
    (hκ : ∀ a, (κ a : L') = ψ (a : L))
    (hφ : ∀ a, π' (κ a) = baseMap σ F F' (π a))
    (r : σ → O') (hr : π' ∘ r = generic σ F F')
    (η : N → MvPolynomial E' (MvPolynomial σ O'))
    (hrow : ∀ j, Achievable (ψ (G.ι G.s)) g' B (unpack (mapped O'.subtype η) M' j))
    (hgen : ∀ j, g' j ∈ Submodule.span O'
      (Set.range (shift (O'.subtype ∘ r) ∘ (MvPolynomial.map ψ ∘ generators mask u))))
    (hvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν' (cols M' q).det)
    (hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ) :
    DetectsProper (noiseFree R₀) := by
  have hcov := covariance ψ κ hκ hφ hsurj' r hr hm hm' U hc η hrow hgen
  apply guarded_second_cube G hπ hsurj hn hM hs mask u hu hν hm (U.basis O) _
    O'.subtype_injective hπ' hν' hm' hvals hsize hcov
  rw [U.mapped_basis]
  exact ha

end WeightedCube.NoiseFree

end

/-!
# A second-cube criterion from scalar tests and finite matrix data

This combines the sharp cube, the representative bound, the finite dual
generator construction, the actual translation matrix of a monomial
table, scalar extension, noise-independent residues and retained minors.
The source filtration is required to be stable along the formal orbit.
The two raw matrix descriptions and the equality of their maximal minor
values are explicit inputs.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Positions

open MvPolynomial Minor Lift Jet Jet.Action NoiseFree

variable {α σ I T E' J N K F F' L L' Γ : Type*} [Field K] [Field F] [Field F']
    [Field L] [Field L'] {O : Subring L} {O' : Subring L'} [Fintype I] [Fintype α]
    (P : Positions I α) (ρ : α → Option σ)
    {D M : ℕ} [DecidableEq (Index I D)]

theorem project_transport (ψ : L →+* L') (r : σ → O') (x : I → L') :
    project (P.mask ρ L') x = shift (O'.subtype ∘ r)
      (extendedProjection (O := O) ψ (P.mask ρ O)
        ((P.tr (fill ρ (-(O'.subtype ∘ r)))).mulVec x)) := by
  have he : (fun i => MvPolynomial.map ψ (MvPolynomial.map O.subtype (P.mask ρ O i))) =
      P.mask ρ L' := by
    funext i
    rw [show MvPolynomial.map O.subtype (P.mask ρ O i) = P.mask ρ L i from
      congrFun (P.map_mask ρ O.subtype) i]
    exact congrFun (P.map_mask ρ ψ) i
  rw [extendedProjection,he]
  exact P.project_back ρ _ x

/-- The transformed list is covered by the original finite inverse
generators after scalar extension and translation. -/
theorem generator_transport (A : Chart I K O) (A' : Chart I K O')
    (ψ : L →+* L') (κ : O →+* O') (hκ : ∀ a, (κ a : L') = ψ (a : L))
    (hι : A'.ι = ψ.comp A.ι) (r : σ → O')
    (hy : A'.y = (P.tr (fill ρ (O'.subtype ∘ r))).mulVec (ψ ∘ A.y))
    (hs : Stable A (P.family ρ K) M)
    (f : T → MvPolynomial I L) (hf : ∀ t, f t ∈ A.layer M)
    (p : Index I D → T) (hn : (cols (coefficients D f) p).det ≠ 0)
    (u' : E' → I → L')
    (hu' : ∀ j, ∃ c : O', (fun i => u' j i - c.val * A'.y i) ∈ A'.Lambda D M) :
    ∀ j, generators (P.mask ρ O') u' j ∈ Submodule.span O' (Set.range
      (shift (O'.subtype ∘ r) ∘
        (MvPolynomial.map ψ ∘ generators (P.mask ρ O) (augmented A.y f p)))) := by
  let U := P.tr (fill ρ (-(O'.subtype ∘ r)))
  have hU : U.mulVec A'.y = ψ ∘ A.y := by
    have hb := P.backward ρ A A' ψ r hy
    have he : O'.subtype ∘ (-r) = -(O'.subtype ∘ r) :=
      funext fun i => map_neg _ _
    rwa [P.matrix_eq,he] at hb
  apply transported_generators A' ψ A.y f p hn U hU
    (fun t => P.transport_tests ρ A A' ψ κ hκ hι r hy hs (hf t)) u' hu'
  intro j
  rw [generators,P.map_mask]
  exact P.project_transport ρ ψ r (u' j)

variable [Fintype σ] [Fintype T] [Fintype J] [DecidableEq J] [Fintype N]
    [Algebra (Params σ F) F'] [IsFractionRing (Params σ F) F']
    [LinearOrder Γ]
    {ν : L → Γ} {ν' : L' → Γ}
    {S : Finset (σ →₀ ℕ)} {B R : ℕ}
    {π : O →+* F} {π' : O' →+* F'}
    {M₀ : Matrix J (S ⊕ N) L} {R₀ : J → Row σ F N}
    {M' : Matrix J (S ⊕ N) L'} {R' : J → Row σ F' N}

/-- Finite criterion for detecting proper support at the original point. -/
theorem certified_second_cube
    (G : Gauss I K O) (A' : Chart I K O')
    (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x) (hsurj : Function.Surjective π)
    (hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x) (hsurj' : Function.Surjective π')
    (hν : Compares O.subtype ν) (hν' : Compares O'.subtype ν')
    (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hmD : D ≤ M) (hy₀ : ∀ i, G.y i ∈ O)
    (hs : ∀ S : Set I, R < Nat.card S → ∃ q, G.Relation S q)
    (f : T → MvPolynomial I L) (hspan : G.chart.layer M = Submodule.span O (Set.range f))
    (p : Index I D → T) (hp : Optimal ν (coefficients D f) p)
    (ψ : L →+* L') (κ : O →+* O') (hκ : ∀ a, (κ a : L') = ψ (a : L))
    (hι : A'.ι = ψ.comp G.ι)
    (hφ : ∀ a, π' (κ a) = baseMap σ F F' (π a))
    (r : σ → O') (hr : π' ∘ r = generic σ F F')
    (hy : A'.y = (P.tr (fill ρ (O'.subtype ∘ r))).mulVec (ψ ∘ G.y))
    (hstable : Stable G.chart (P.family ρ K) M)
    (u' : E' → I → L')
    (hu' : ∀ j, ∃ c : O', (fun i => u' j i - c.val * A'.y i) ∈ A'.Lambda D M)
    (hm : Represents O.subtype π M₀ R₀) (hm' : Represents O'.subtype π' M' R')
    (U : Slots σ (Option (Index I D)) N)
    (hc : U.Complete M₀ (G.ι G.s)
      (generators (P.mask ρ O) (augmented G.y f p)) B)
    (ha : ∀ j, Achievable (G.ι G.s) (generators (P.mask ρ O) (augmented G.y f p)) B
      (NoiseFree.unpack (U.basis L) M₀ j))
    (η : N → MvPolynomial E' (MvPolynomial σ O'))
    (hrow : ∀ j, Achievable (ψ (G.ι G.s)) (generators (P.mask ρ O') u') B
      (NoiseFree.unpack (mapped O'.subtype η) M' j))
    (hvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν' (cols M' q).det)
    (hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ) :
    DetectsProper (noiseFree R₀) := by
  have hi := G.chart.independent_coefficients hy₀ hmD hspan.le
  have hne := optimal_ne_zero hν hi hp
  obtain ⟨N₀,hN₀⟩ := normalize hν hp hne
  have hb := G.chart.inverse_bounded hspan hN₀
  have hf : ∀ t, f t ∈ G.chart.layer M := by
    intro t
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self t)
  have hgen := P.generator_transport ρ G.chart A' ψ κ hκ hι r hy hstable f hf p hne u' hu'
  exact transported_second_cube G hπ hsurj hn hM hs (P.mask ρ O) (augmented G.y f p)
    (augmented_mem G.chart f p hb) hν hm U hc ha hπ' hsurj' hν' hm'
    ψ κ hκ hφ r hr η hrow hgen hvals hsize

end WeightedCube.Table.Positions

end
