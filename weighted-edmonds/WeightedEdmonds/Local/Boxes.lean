import WeightedEdmonds.Cube.OpenSets
import WeightedEdmonds.Local.Jets

/-!
# From the complementary cube to injectivity on the missing columns

The coefficient positions are a finite embedded set of monomials. The
kernel is explicitly restricted to polynomials supported on this set.
The response is the same first-order derivative used by the slope solver.
The final theorem applies the generic cube lemma to this very kernel.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ ι K : Type} [Fintype σ]

section Packing

variable [CommRing K]

/-- A row is observed exactly when some label does not occur. -/
def proper (pos : σ ↪ (μ →₀ Nat)) (x : σ) : Prop := ∃ i, pos x i = 0

def pack (pos : σ ↪ (μ →₀ Nat)) (v : σ → K) : MvPolynomial μ K :=
  ∑ x, monomial (pos x) (v x)

theorem pack_coeff (pos : σ ↪ (μ →₀ Nat)) (v : σ → K) (x : σ) :
    coeff (pos x) (pack pos v) = v x := by
  classical
  unfold pack
  rw [coeff_sum, Fintype.sum_eq_single x]
  · simp
  · intro y h
    rw [coeff_monomial, if_neg (pos.injective.ne h)]

theorem pack_other (pos : σ ↪ (μ →₀ Nat)) (v : σ → K)
    (m : μ →₀ Nat) (hm : m ∉ Set.range pos) :
    coeff m (pack pos v) = 0 := by
  classical
  rw [pack, coeff_sum]
  apply Finset.sum_eq_zero
  intro y _
  rw [coeff_monomial, if_neg (show pos y ≠ m from fun h => hm ⟨y,h⟩)]

theorem pack_properZero (pos : σ ↪ (μ →₀ Nat)) (v : σ → K)
    (hv : Supported (proper pos) v) : WeightedCube.ProperZero (pack pos v) := by
  intro m hm
  by_cases h : m ∈ Set.range pos
  · obtain ⟨x,rfl⟩ := h
    rw [pack_coeff, hv x hm]
  · exact pack_other pos v _ h

end Packing

variable [Field K] [DecidableEq σ]

/-- The degree restriction is part of the kernel: coefficients off the
finite set are zero. The defining linear forms are exactly the entries
used in the finite reconstruction matrix. -/
def columnKernel (pos : σ ↪ (μ →₀ Nat)) (g : ι → Test σ K) :
    Submodule K (MvPolynomial μ K) where
  carrier := {p | (∀ m ∉ Set.range pos, coeff m p = 0) ∧
    ∀ r m, ∑ x, coeff (pos x) p * entry g r m x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    refine ⟨fun m hm => ?_, fun r m => ?_⟩
    · rw [coeff_add, hp.1 m hm, hq.1 m hm, zero_add]
    · simp only [coeff_add, add_mul, Finset.sum_add_distrib, hp.2 r m, hq.2 r m, add_zero]
  smul_mem' := by
    intro c p hp
    refine ⟨fun m hm => ?_, fun r m => ?_⟩
    · rw [coeff_smul, hp.1 m hm, smul_zero]
    · simp only [coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hp.2 r m, mul_zero]

theorem pack_kernel (pos : σ ↪ (μ →₀ Nat)) (g : ι → Test σ K) (v : σ → K)
    (hz : ∀ r, tangent (g r) v = 0) : pack pos v ∈ columnKernel pos g := by
  refine ⟨pack_other pos v, ?_⟩
  intro r m
  simp only [pack_coeff]
  rw [← response_coeff, response, hz, coeff_zero]

/-- The cube's proper projection test is equivalent to the good response
condition of line reconstruction. -/
theorem detects_iff_good (pos : σ ↪ (μ →₀ Nat)) (g : ι → Test σ K) :
    WeightedCube.DetectsProper (columnKernel pos g) ↔ Good (proper pos) g := by
  constructor
  · intro hd v hv hz x
    have he := hd _ (pack_kernel pos g v hz) (pack_properZero pos v hv)
    rw [← pack_coeff pos v x, he, coeff_zero]
  · intro hg p hp hz
    let v := fun x => coeff (pos x) p
    have hv : Supported (proper pos) v := fun x hx => hz (pos x) hx
    have ht : ∀ r, tangent (g r) v = 0 := by
      intro r
      apply MvPolynomial.ext
      intro m
      rw [coeff_zero]
      change coeff m (response g v r) = 0
      rw [response_coeff]
      exact hp.2 r m
    apply MvPolynomial.ext
    intro m
    rw [coeff_zero]
    by_cases h : m ∈ Set.range pos
    · obtain ⟨x,rfl⟩ := h
      exact hg _ hv ht x
    · exact hp.1 m h

/-- For every list of ℓ positions one nonzero coefficient row is supported
inside the list. This is the local consequence of the sparse equations in
the unshifted test family. -/
def LocalRows (g : ι → Test σ K) (ℓ : Nat) : Prop :=
  ∀ t : Fin ℓ ↪ σ, ∃ r m,
    (∃ j, entry g r m (t j) ≠ 0) ∧ ∀ x ∉ Set.range t, entry g r m x = 0

theorem local_row_relations (pos : σ ↪ (μ →₀ Nat)) (g : ι → Test σ K)
    {ℓ : Nat} (hl : LocalRows g ℓ) :
    WeightedCube.RowRelations (columnKernel pos g) ℓ := by
  apply WeightedCube.rowRelations_of_support (V := columnKernel pos g) (Set.range pos)
    (fun _ hp => hp.1)
  intro t ht
  let u := fun j => Classical.choose (ht j)
  have hu : ∀ j, pos (u j) = t j := fun j => Classical.choose_spec (ht j)
  have hinj : Function.Injective u := by
    intro i j hij
    exact t.injective ((hu i).symm.trans ((congrArg pos hij).trans (hu j)))
  obtain ⟨r,m,hn,ho⟩ := hl ⟨u,hinj⟩
  refine ⟨fun j => entry g r m (u j), hn, ?_⟩
  intro p hp
  calc
    _ = ∑ x, coeff (pos x) p * entry g r m x := by
      apply Fintype.sum_of_injective u hinj
      · intro x hx
        rw [ho x hx, mul_zero]
      · intro j
        rw [hu, mul_comm]
    _ = 0 := hp.2 r m

section Generic

end Generic

end WSlope

end

/-!
# Translation in a finite monomial order ideal

An order ideal contains all smaller monomials of each retained position.
This includes the bounded individual-degree box used for coefficient rows.
Translation operates by an explicit finite matrix on these positions.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ K : Type} [CommRing K]

def DownClosed (pos : σ ↪ (μ →₀ Nat)) : Prop :=
  ∀ x : σ, ∀ m : μ →₀ Nat, (∀ i, m i ≤ pos x i) → m ∈ Set.range pos

theorem downClosed_box (pos : σ ↪ (μ →₀ Nat)) (d : Nat)
    (h : ∀ m, m ∈ Set.range pos ↔ ∀ i, m i ≤ d) : DownClosed pos := by
  intro x m hm
  apply (h m).mpr
  intro i
  exact (hm i).trans ((h (pos x)).mp ⟨x,rfl⟩ i)

theorem shift_monomial_degree [Nontrivial K] (r : μ → K) (m : μ →₀ Nat) (a : K) (i : μ) :
    degreeOf i (WeightedCube.shift r (monomial m a)) ≤ m i := by
  classical
  rw [monomial_eq, map_mul, WeightedCube.shift_C, Finsupp.prod, map_prod]
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ j ∈ m.support, if i = j then m j else 0 := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_pow, WeightedCube.shift, eval₂Hom_X']
      apply (degreeOf_pow_le _ _ _).trans
      have hd := degreeOf_add_le i (X j : MvPolynomial μ K) (C (r j))
      rw [degreeOf_X, degreeOf_C, Nat.max_eq_left (Nat.zero_le _)] at hd
      split_ifs with h
      · rw [if_pos h] at hd
        exact (Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_one _)
      · rw [if_neg h] at hd
        exact (Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_zero _)
    _ ≤ m i := by
      rw [Finset.sum_ite_eq]
      split <;> simp

variable [Fintype σ]

def unpack (pos : σ ↪ (μ →₀ Nat)) (p : MvPolynomial μ K) : σ → K :=
  fun x => coeff (pos x) p

def Inside (pos : σ ↪ (μ →₀ Nat)) (p : MvPolynomial μ K) : Prop :=
  ∀ m ∉ Set.range pos, coeff m p = 0

theorem pack_unpack (pos : σ ↪ (μ →₀ Nat)) (p : MvPolynomial μ K)
    (hp : Inside pos p) : pack pos (unpack pos p) = p := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m ∈ Set.range pos
  · obtain ⟨x,rfl⟩ := hm
    rw [pack_coeff]
    rfl
  · rw [pack_other _ _ _ hm, hp m hm]

theorem shift_pack_inside [Nontrivial K] (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → K) (v : σ → K) : Inside pos (WeightedCube.shift r (pack pos v)) := by
  intro m hm
  rw [pack, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro x _
  by_contra hn
  apply hm
  apply hd x m
  intro i
  exact (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans
    (shift_monomial_degree r (pos x) (v x) i)

theorem shift_inside [Nontrivial K] (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → K) (p : MvPolynomial μ K) (hp : Inside pos p) :
    Inside pos (WeightedCube.shift r p) := by
  rw [← pack_unpack pos p hp]
  exact shift_pack_inside pos hd r _

/-- Matrix of translation with the output coordinate first. -/
def shiftEntry (pos : σ ↪ (μ →₀ Nat)) (r : μ → K) (i j : σ) : K :=
  coeff (pos i) (WeightedCube.shift r (monomial (pos j) 1))

def transformVec (M : σ → σ → K) (v : σ → K) (i : σ) : K :=
  ∑ j, M i j * v j

theorem shift_vector (pos : σ ↪ (μ →₀ Nat)) (r : μ → K)
    (v : σ → K) :
    transformVec (shiftEntry pos r) v = unpack pos (WeightedCube.shift r (pack pos v)) := by
  funext i
  unfold transformVec unpack pack
  rw [map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : monomial (pos j) (v j) = (C (v j) * monomial (pos j) 1 : MvPolynomial μ K) :=
    by rw [C_mul_monomial, mul_one]
  rw [he, map_mul, WeightedCube.shift_C, coeff_C_mul, mul_comm]
  rfl

theorem transform_shift [Nontrivial K] (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → K) (v : σ → K) :
    pack pos (transformVec (shiftEntry pos r) v) = WeightedCube.shift r (pack pos v) := by
  rw [shift_vector, pack_unpack _ _ (shift_pack_inside pos hd r v)]

theorem shift_vector_inverse [Nontrivial K] (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → K) (v : σ → K) :
    transformVec (shiftEntry pos r) (transformVec (shiftEntry pos (-r)) v) = v := by
  rw [shift_vector, transform_shift pos hd, WeightedCube.shift_undo]
  exact funext fun i => pack_coeff pos v i

end WSlope

end

/-!
# Sparse multiaffine tests give local coefficient rows

The coefficient-of-a-line tangent used in reconstruction agrees on each
basis vector with the formal partial derivative over any commutative ring.
A reduced nonzero multiaffine test with zero constant coefficient therefore
supplies a nonzero row supported on the selected positions in every
characteristic. Combined with the cube this implies the required injectivity.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ ι K : Type} [DecidableEq σ]

section Tangent

variable [CommRing K]

theorem tangent_unit_X (i j : σ) :
    tangent (X j : Test σ K) (unitVec K i) = pderiv i (X j) := by
  by_cases h : j = i
  · subst j
    rw [tangent_X, pderiv_X_self, unitVec, if_pos rfl, map_one]
  · rw [tangent_X, pderiv_X_of_ne h, unitVec, if_neg (Ne.symm h), map_zero]

theorem tangent_unit (f : Test σ K) (i : σ) :
    tangent f (unitVec K i) = pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [tangent_C, pderiv_C]
  | add f g hf hg => rw [tangent_add, map_add, hf, hg]
  | mul_X f x hf => rw [tangent_mul, pderiv_mul, hf, tangent_unit_X, add_comm]

end Tangent

variable [Field K] [Fintype σ]

/-- The internal-translation coefficient at zero is sufficient here. -/
def SparseTests (g : ι → Test σ K) (ℓ : Nat) : Prop :=
  ∀ t : Fin ℓ ↪ σ, ∃ r,
    g r ≠ 0 ∧ coeff 0 (g r) = 0 ∧
      (∀ m, coeff m (g r) ≠ 0 → ∀ i, m i ≤ 1) ∧
      ∀ x ∈ (g r).vars, x ∈ Set.range t

omit [Fintype σ] in
theorem localRows_of_sparse (g : ι → Test σ K) {ℓ : Nat} (hs : SparseTests g ℓ) :
    LocalRows g ℓ := by
  intro t
  obtain ⟨r,hne,h0,ha,hv⟩ := hs t
  obtain ⟨i,hi⟩ := WeightedCube.multiaffine_gradient hne h0 ha
  have hx : i ∈ (g r).vars :=
    Classical.byContradiction fun h => hi (pderiv_eq_zero_of_notMem_vars h)
  obtain ⟨j,rfl⟩ := hv i hx
  have hm : ∃ m, coeff m (pderiv (t j) (g r)) ≠ 0 := by
    by_contra! hc
    apply hi
    apply MvPolynomial.ext
    intro m
    rw [hc, coeff_zero]
  obtain ⟨m,hm⟩ := hm
  refine ⟨r,m,⟨j,?_⟩,?_⟩
  · rw [entry, tangent_unit]
    exact hm
  · intro x h
    have h' : x ∉ (g r).vars := fun hv' => h (hv x hv')
    rw [entry, tangent_unit, pderiv_eq_zero_of_notMem_vars h', coeff_zero]

section Generic

end Generic

end WSlope

end

/-!
# Translation is a linear group action in finite coordinates

These identities hold over a coefficient ring with formal parameters and
over its specializations, so no interpolation over the ground field is used.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ R S : Type} [CommRing R] [CommRing S]

theorem map_shiftEntry (φ : R →+* S) (pos : σ ↪ (μ →₀ Nat))
    (r : μ → R) (i j : σ) :
    φ (shiftEntry pos r i j) = shiftEntry pos (φ ∘ r) i j := by
  unfold shiftEntry
  rw [← MvPolynomial.coeff_map, WeightedCube.map_shift, MvPolynomial.map_monomial, map_one]

variable [Fintype σ]

def translateVec (pos : σ ↪ (μ →₀ Nat)) (r : μ → R) (v : σ → R) : σ → R :=
  transformVec (shiftEntry pos r) v

theorem map_translateVec (φ : R →+* S) (pos : σ ↪ (μ →₀ Nat))
    (r : μ → R) (v : σ → R) :
    φ ∘ translateVec pos r v = translateVec pos (φ ∘ r) (φ ∘ v) := by
  funext i
  unfold translateVec transformVec
  simp only [Function.comp_apply, map_sum, map_mul, map_shiftEntry]

theorem translateVec_add (pos : σ ↪ (μ →₀ Nat))
    (r : μ → R) (v w : σ → R) :
    translateVec pos r (v+w) = translateVec pos r v + translateVec pos r w := by
  funext i
  simp only [translateVec, transformVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem translateVec_scale (pos : σ ↪ (μ →₀ Nat))
    (r : μ → R) (c : R) (v : σ → R) :
    translateVec pos r (fun i => c * v i) = fun i => c * translateVec pos r v i := by
  funext i
  unfold translateVec transformVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem translateVec_compose [Nontrivial R] (pos : σ ↪ (μ →₀ Nat))
    (hd : DownClosed pos) (r s : μ → R) (v : σ → R) :
    translateVec pos r (translateVec pos s v) = translateVec pos (r+s) v := by
  unfold translateVec
  rw [shift_vector, transform_shift pos hd, WeightedCube.shift_add, shift_vector]

theorem translateVec_zero (pos : σ ↪ (μ →₀ Nat)) (v : σ → R) :
    translateVec pos 0 v = v := by
  rw [translateVec, shift_vector, WeightedCube.shift_zero]
  exact funext fun i => pack_coeff pos v i

/-- The algebraic identity behind internal covariance. The translated point
is T(r)h. The two sides apply T(v) to the original point with pulled-back
noise, or T(v-r) to the translated point with its original noise. -/
theorem translated_noise_identity [Nontrivial R] (pos : σ ↪ (μ →₀ Nat))
    (hd : DownClosed pos) (v r : μ → R) (h U : σ → R) (c : R) :
    translateVec pos v (h + (fun i => c * translateVec pos (-r) U i)) =
      translateVec pos (v-r) (translateVec pos r h + (fun i => c * U i)) := by
  rw [translateVec_add, translateVec_add, translateVec_scale, translateVec_scale,
    translateVec_compose pos hd, translateVec_compose pos hd, sub_add_cancel, sub_eq_add_neg]

end WSlope

end

/-!
# Linear changes of the noise variables

The coefficient-of-a-line derivative satisfies the chain rule for a linear
substitution, and any invertible change preserves polynomial identities.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ K : Type} [Field K] [Fintype σ]

def linearVars (M : σ → σ → K) (i : σ) : Test σ K :=
  ∑ j, C (M i j) * X j

def linearPull (M : σ → σ → K) : Test σ K →+* Test σ K :=
  MvPolynomial.eval₂Hom C (linearVars M)

@[simp] theorem linearPull_C (M : σ → σ → K) (a : K) :
    linearPull M (C a) = C a := MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem linearPull_X (M : σ → σ → K) (i : σ) :
    linearPull M (X i) = linearVars M i := MvPolynomial.eval₂Hom_X' _ _ _

omit [Fintype σ] in
theorem tangent_sum {α : Type} (s : Finset α) (g : α → Test σ K) (v : σ → K) :
    tangent (∑ i ∈ s, g i) v = ∑ i ∈ s, tangent (g i) v := by
  unfold tangent
  rw [map_sum, Polynomial.finset_sum_coeff]

theorem tangent_linearVars (M : σ → σ → K) (v : σ → K) (i : σ) :
    tangent (linearVars M i) v = C (transformVec M v i) := by
  unfold linearVars transformVec
  rw [tangent_sum, map_sum]
  simp only [tangent_mul, tangent_C, tangent_X, zero_mul, add_zero, map_mul]

theorem tangent_chain (M : σ → σ → K) (g : Test σ K) (v : σ → K) :
    tangent (linearPull M g) v = linearPull M (tangent g (transformVec M v)) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, tangent_add, hf, hg, tangent_add, map_add]
  | mul_X f x hf =>
      rw [map_mul, tangent_mul, hf, tangent_mul, tangent_X, map_add, map_mul, map_mul,
        linearPull_X, tangent_linearVars, linearPull_C]

theorem linearPull_inverse (M N : σ → σ → K)
    (h : ∀ v, transformVec M (transformVec N v) = v) (g : Test σ K) :
    linearPull N (linearPull M g) = g := by
  classical
  have he (i j : σ) : ∑ k, M i k * N k j = unitVec K j i := by
    have hu := congrFun (h (unitVec K j)) i
    simpa [transformVec, unitVec, mul_ite] using hu
  have hx (i : σ) : linearPull N (linearPull M (X i)) = X i := by
    rw [linearPull_X, linearVars, map_sum]
    simp only [map_mul, linearPull_C, linearPull_X, linearVars, Finset.mul_sum,
      ← mul_assoc]
    simp only [← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, he]
    simp [unitVec, apply_ite C, ite_mul]
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f x hf => rw [map_mul, map_mul, hf, hx]

theorem tangent_pull_zero (M N : σ → σ → K)
    (h : ∀ v, transformVec M (transformVec N v) = v)
    (g : Test σ K) (v : σ → K)
    (ht : tangent (linearPull M g) v = 0) : tangent g (transformVec M v) = 0 := by
  rw [tangent_chain] at ht
  have hh := congrArg (linearPull N) ht
  rw [linearPull_inverse M N h, map_zero] at hh
  exact hh

end WSlope

end

/-!
# Raw test evaluation commutes with translation and scalar maps

The raw test has the form f(T(v)(h+cU)). We first prove its covariance
over a general coefficient ring, prior to coefficient extraction.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ K R S : Type} [Fintype σ] [CommRing K] [CommRing R] [CommRing S]

def rawTest (φ : K →+* R) (pos : σ ↪ (μ →₀ Nat))
    (v : μ → R) (h U : σ → R) (c : R) (f : Test σ K) : R :=
  MvPolynomial.eval₂Hom φ (translateVec pos v (h + (fun i => c * U i))) f

theorem rawTest_map (φ : K →+* R) (ψ : R →+* S) (pos : σ ↪ (μ →₀ Nat))
    (v : μ → R) (h U : σ → R) (c : R) (f : Test σ K) :
    ψ (rawTest φ pos v h U c f) =
      rawTest (ψ.comp φ) pos (ψ ∘ v) (ψ ∘ h) (ψ ∘ U) (ψ c) f := by
  unfold rawTest
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  change ψ ∘ translateVec pos v _ = _
  rw [map_translateVec]
  congr 1
  funext i
  simp only [Function.comp_apply, Pi.add_apply, map_add, map_mul]

theorem rawTest_transport [Nontrivial S] (φ : K →+* R) (A B : R →+* S)
    (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (v : μ → R) (h h' U : σ → R) (c : R) (r : μ → S) (f : Test σ K)
    (hφ : A.comp φ = B.comp φ) (hv : B ∘ v = A ∘ v - r)
    (hh : B ∘ h' = translateVec pos r (A ∘ h))
    (hu : A ∘ U = translateVec pos (-r) (B ∘ U)) (hc : A c = B c) :
    A (rawTest φ pos v h U c f) = B (rawTest φ pos v h' U c f) := by
  rw [rawTest_map, rawTest_map, hφ, hv, hh, hu, hc]
  unfold rawTest
  rw [translated_noise_identity pos hd]

theorem rawTest_base (θ : K →+* S) (φ : S →+* R) (pos : σ ↪ (μ →₀ Nat))
    (v : μ → R) (h U : σ → R) (c : R) (f : Test σ K) :
    rawTest φ pos v h U c (MvPolynomial.map θ f) =
      rawTest (φ.comp θ) pos v h U c f := by
  unfold rawTest
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f x hf => rw [map_mul, map_mul, hf, MvPolynomial.map_X, map_mul, eval₂Hom_X', eval₂Hom_X']

end WSlope

end

/-!
# Covariance from an identity of the translated test rows

It suffices that the original tests after the inverse linear coordinate
change are linear combinations of the new tests. This is an identity of
polynomials, prior to any derivatives. The derivation of kernel covariance
includes the finite degree bound and scalar descent.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ ι κ K F : Type} [Field K] [Field F] [Fintype σ] [DecidableEq σ]

/-- Polynomial row identities, with an arbitrary finite set of summands
for each original test. -/
def PulledRows (M : σ → σ → F) (g : ι → Test σ F) (g' : κ → Test σ F) : Prop :=
  ∀ r, ∃ (s : Finset κ) (c : κ → F),
    linearPull M (g r) = ∑ j ∈ s, C (c j) * g' j

omit [DecidableEq σ] in
theorem tangent_of_pulled {M N : σ → σ → F}
    (hi : ∀ v, transformVec M (transformVec N v) = v)
    {g : ι → Test σ F} {g' : κ → Test σ F}
    (hp : PulledRows M g g') (v : σ → F)
    (hz : ∀ j, tangent (g' j) v = 0) (r : ι) :
    tangent (g r) (transformVec M v) = 0 := by
  apply tangent_pull_zero M N hi
  obtain ⟨s,c,hc⟩ := hp r
  rw [hc, tangent_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [tangent_mul, tangent_C, hz, mul_zero, zero_mul, zero_add]

theorem kernel_tangent (pos : σ ↪ (μ →₀ Nat)) (g : ι → Test σ K)
    (p : MvPolynomial μ K) (hp : p ∈ columnKernel pos g) (r : ι) :
    tangent (g r) (unpack pos p) = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  change coeff m (response g (unpack pos p) r) = 0
  rw [response_coeff]
  exact hp.2 r m

theorem kernel_pull (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (r : μ → F) {g : ι → Test σ F} {g' : κ → Test σ F}
    (hp : PulledRows (shiftEntry pos (-r)) g g')
    (p : MvPolynomial μ F) (h : p ∈ columnKernel pos g') :
    WeightedCube.shift (-r) p ∈ columnKernel pos g := by
  have hi : ∀ v, transformVec (shiftEntry pos (-r)) (transformVec (shiftEntry pos r) v) = v := by
    intro v
    simpa only [neg_neg] using shift_vector_inverse pos hd (-r) v
  have ht := tangent_of_pulled hi hp (unpack pos p) (kernel_tangent pos g' p h)
  rw [shift_vector, pack_unpack pos p h.1] at ht
  have hh := pack_kernel pos g _ ht
  rw [pack_unpack _ _ (shift_inside pos hd _ _ h.1)] at hh
  exact hh

/-- The kernel after extension of scalars lies in the span of the
coefficientwise image of the original kernel. -/
theorem kernel_descent (pos : σ ↪ (μ →₀ Nat))
    (φ : K →+* F) (g : ι → Test σ K) (q : MvPolynomial μ F)
    (hq : q ∈ columnKernel pos (mapTests φ g)) :
    q ∈ Submodule.span F
      (MvPolynomial.map φ '' (columnKernel pos g : Set (MvPolynomial μ K))) := by
  apply WeightedCube.projected_mem_span
  intro l hl
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [WeightedCube.coeff_project, hq.1 m hm, map_zero]
  · intro a m
    have hs := congrArg l (hq.2 a m)
    rw [map_sum, map_zero] at hs
    apply Eq.trans _ hs
    apply Finset.sum_congr rfl
    intro x _
    rw [WeightedCube.coeff_project, ← map_entry, mul_comm, mul_comm (coeff _ q), hl]

section Generic

variable [Algebra (WeightedCube.Params μ K) F]

theorem covariance_of_pulled (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    {g : ι → Test σ K} {g' : κ → Test σ F}
    (hp : PulledRows (shiftEntry pos (-WeightedCube.generic μ K F))
      (mapTests (WeightedCube.baseMap μ K F) g) g') :
    WeightedCube.Covariant (columnKernel pos g) (columnKernel pos g') := by
  intro p h
  let r := WeightedCube.generic μ K F
  refine ⟨WeightedCube.shift (-r) p, ?_, (WeightedCube.shift_undo r p).symm⟩
  exact kernel_descent pos (WeightedCube.baseMap μ K F) g _ (kernel_pull pos hd r hp p h)

variable [Fintype μ] [IsFractionRing (WeightedCube.Params μ K) F]

theorem good_of_pulled (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    {g : ι → Test σ K} {g' : κ → Test σ F}
    {ℓ : Nat} (hl : LocalRows g ℓ) (hℓ : ℓ ≤ 2 ^ Fintype.card μ)
    (hp : PulledRows (shiftEntry pos (-WeightedCube.generic μ K F))
      (mapTests (WeightedCube.baseMap μ K F) g) g') :
    Good (proper pos) g' :=
  (detects_iff_good pos g').mp
    (WeightedCube.local_kernel_detects (local_row_relations pos g hl) hℓ
      (covariance_of_pulled pos hd hp))

end Generic

end WSlope

end

/-!
# Coefficient rows in the internal translation variables

The test family is grouped by the raw relation. Its second index represents
a monomial in the internal variables v. A single polynomial identity per
group gives the linear combinations used to transport the response kernels.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ μ ι β F K : Type} [Field F] [Field K] [Fintype β]

/-- One polynomial in the internal variables, with polynomial noise coefficients. -/
def bundle (vp : β ↪ (μ →₀ Nat)) (g : ι × β → Test σ F) (a : ι) :
    MvPolynomial μ (Test σ F) :=
  ∑ b, monomial (vp b) (g (a,b))

theorem bundle_coeff (vp : β ↪ (μ →₀ Nat))
    (g : ι × β → Test σ F) (a : ι) (i : β) :
    coeff (vp i) (bundle vp g a) = g (a,i) := by
  classical
  unfold bundle
  rw [coeff_sum, Fintype.sum_eq_single i]
  · simp
  · intro j h
    rw [coeff_monomial, if_neg (vp.injective.ne h)]

theorem shift_monomial_internal (r : μ → F) (s t : μ →₀ Nat) (y : Test σ F) :
    coeff s (WeightedCube.shift (C ∘ r) (monomial t y)) =
      C (coeff s (WeightedCube.shift r (monomial t 1))) * y := by
  have he : monomial t y = C y *
      MvPolynomial.map C (monomial t (1 : F)) := by
    rw [MvPolynomial.map_monomial, map_one, C_mul_monomial, mul_one]
  rw [he, map_mul, WeightedCube.shift_C, ← WeightedCube.map_shift, coeff_C_mul,
    MvPolynomial.coeff_map, mul_comm]

theorem bundle_shift_coeff (vp : β ↪ (μ →₀ Nat))
    (r : μ → F) (g : ι × β → Test σ F) (a : ι) (i : β) :
    coeff (vp i) (WeightedCube.shift (C ∘ r) (bundle vp g a)) =
      ∑ j, C (shiftEntry vp r i j) * g (a,j) := by
  rw [bundle, map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun j _ => shift_monomial_internal r _ _ _

variable [Fintype σ]

/-- In coordinates this states g(v,T(-r)U)=g'(v-r,U) for each raw
relation. This is the inverse form of the translation identity. -/
def InternalIdentity (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (r : μ → F) (g g' : ι × β → Test σ F) : Prop :=
  ∀ a, MvPolynomial.map (linearPull (shiftEntry pos (-r))) (bundle vp g a) =
    WeightedCube.shift (C ∘ (-r)) (bundle vp g' a)

theorem pulled_of_internal (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (r : μ → F) (g g' : ι × β → Test σ F) (hi : InternalIdentity pos vp r g g') :
    PulledRows (shiftEntry pos (-r)) g g' := by
  classical
  rintro ⟨a,i⟩
  refine ⟨Finset.univ.image (Prod.mk a), fun j => shiftEntry vp (-r) i j.2, ?_⟩
  have h := congrArg (coeff (vp i)) (hi a)
  rw [MvPolynomial.coeff_map, bundle_coeff, bundle_shift_coeff] at h
  rw [Finset.sum_image]
  · exact h
  · intro x _ y _ he
    exact congrArg Prod.snd he

section Generic

variable [DecidableEq σ] [Fintype μ]
variable [Algebra (WeightedCube.Params μ K) F] [IsFractionRing (WeightedCube.Params μ K) F]

/-- Local sparse tangent rows and the identity in v,U suffice. The
generic projection and kernel covariance are conclusions. -/
theorem good_of_internal (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) {g : ι × β → Test σ K} {g' : ι × β → Test σ F}
    {ℓ : Nat} (hl : LocalRows g ℓ) (hℓ : ℓ ≤ 2 ^ Fintype.card μ)
    (hi : InternalIdentity pos vp (WeightedCube.generic μ K F)
      (mapTests (WeightedCube.baseMap μ K F) g) g') :
    Good (proper pos) g' :=
  good_of_pulled pos hd hl hℓ (pulled_of_internal pos vp _ _ _ hi)

end Generic

end WSlope

end
