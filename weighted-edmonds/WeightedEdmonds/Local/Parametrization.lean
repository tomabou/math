import WeightedEdmonds.Local.Certificates
import WeightedEdmonds.Scaling.Centers

/-!
# Exact relations give an open set of good centers

The only algebraic input is a list of nonzero multiaffine relations
covering every set of ℓ local coordinates and satisfied by exact lifts of
the truncated blocks. The noise orders, extended tests, nonzero minors,
and common displacement are all obtained by the preceding arguments.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial Raw

variable {P s d ℓ : Nat} {σ μ ι β K : Type} [Field K]

/-- A multiaffine equation for every set of ℓ coordinates. -/
structure SparseFamily (f : ι → Test σ K) (ℓ : Nat) : Prop where
  nonzero : ∀ a, f a ≠ 0
  sparse : ∀ t : Fin ℓ ↪ σ, ∃ a, (∀ i, degreeOf i (f a) ≤ 1) ∧
    ∀ i ∉ Set.range t, degreeOf i (f a) = 0

variable [Fintype μ] [DecidableEq μ]

/-- The same raw relations hold on an exact lift at every displacement.
The lift has the given block coefficients below order P. -/
def ExactLifts (A : Full P d μ K) (f : ι → Test (Local s d) K) : Prop :=
  ∀ (e : Block s μ) (θ : μ → K), ∃ D : Local s d → Tail K,
    ∀ a, MvPolynomial.eval₂Hom Polynomial.C
      (fullSlice (centerPart e (observe s (moved A θ))) D) (f a) = 0

theorem attained_lift (hs : s < Fintype.card μ) (A : Full P d μ K)
    (e : Block s μ) (f : ι → Test (Local s d) K) (ord : ι → Nat)
    (hl : UniversalLower A e f ord) (θ : μ → K) (D : Local s d → Tail K)
    (ha : ∀ a, knownReduced (centerPart e (observe s (moved A θ))) f ord a ≠ 0)
    (a : ι) :
    (evalSlice P (fullSlice (centerPart e (observe s (moved A θ))) D) (f a)).coeff
      (ord a) ≠ 0 := by
  obtain ⟨j,hj⟩ := outside_block hs e
  have hraw := lower_with_tail (lower_at_origin _ e f ord (hl.moved θ) j hj) D
  have hn := ha a
  simp only [knownReduced_move hraw, exactReduced_slice] at hn
  intro hz
  exact hn (by rw [hz,map_zero])

variable [Fintype ι] [Infinite K]

theorem reference_exists (hs : s < Fintype.card μ) (A : Full P d μ K)
    (e : Block s μ) (f : ι → Test (Local s d) K)
    (hf : SparseFamily f ℓ) (hl : ExactLifts A f) :
    ∃ ord θ D, Unshifted A e f ord ∧ RawReference A e f ord ℓ θ D := by
  obtain ⟨ord,hu,ho⟩ := common_orders A e f hf.nonzero
  obtain ⟨θ,ha⟩ := ho.exists_point
  obtain ⟨D,hd⟩ := hl e θ
  have hatt := attained_lift hs A e f ord hu.universal θ D ha
  refine ⟨ord,θ,D,hu,?_,hatt⟩
  intro t
  obtain ⟨a,hm,hv⟩ := hf.sparse t
  exact ⟨a,hd a,hatt a,hm,hv⟩

theorem certified_open [Fintype β] (hs : s < Fintype.card μ) (A : Full P d μ K)
    (f : ι → Test (Local s d) K) (hf : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s)
    (hl : ExactLifts A f) (vp : β ↪ (Fin s →₀ Nat)) (hz : ∃ b, vp b = 0)
    (sys : System s d (ι × β) K) (ht : Expanded (box (Fin s) d) vp f sys.tests)
    (hp : sys.peers = peers)
    (hb : ∃ B : Nat, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B) :
    HoldsOpen (fun c => Certified sys (moved A c)) := by
  let F := FractionRing (WeightedCube.Params (Fin s) K)
  apply holdsOpen_certified sys A hb (WeightedCube.baseMap (Fin s) K F)
  intro e
  obtain ⟨ord,θ,D,hu,href⟩ := reference_exists hs A e f hf hl
  exact ⟨grouped ord,generic_witness hs A e vp hz f sys ht hp ord
    (hu.expanded vp hz sys.tests ht) hℓ θ D href⟩

end WSlope.Global

end

/-!
# End-to-end sparse evaluation from raw local relations

The test system is built from the internal monomial supports and an order
cutoff computed from the expanded test degrees. Over every infinite field,
the local multiaffine relations imply a nonempty open set of centers
suitable for reconstructing every value and sparse snapshot.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial Raw

variable {P s d ℓ : Nat} {σ μ ι K : Type} [Field K] [Fintype ι]

def testDegree [Fintype σ] (tests : ι → Test σ K) : Nat :=
  Finset.univ.sup fun a => (tests a).support.sup mass

theorem testDegree_bound [Fintype σ] (tests : ι → Test σ K) (a : ι)
    (m : σ →₀ Nat) (hm : m ∈ (tests a).support) :
    mass m ≤ testDegree tests :=
  (Finset.le_sup (f := mass) hm).trans
    (Finset.le_sup (f := fun b => (tests b).support.sup mass) (Finset.mem_univ a))

abbrev Internal (f : ι → Test (Local s d) K) :=
  {x // x ∈ cover (box (Fin s) d) f}

def canonical (P : Nat) (f : ι → Test (Local s d) K) :
    System s d (ι × Internal f) K where
  tests := boxTests f
  peers := peers
  bound := testDegree (boxTests f) * P

variable [Fintype μ] [DecidableEq μ] [Infinite K]

theorem canonical_open (hs : s < Fintype.card μ) (A : Full P d μ K)
    (f : ι → Test (Local s d) K) (hf : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s)
    (hl : ExactLifts A f) :
    HoldsOpen (fun c => Certified (canonical P f) (moved A c)) :=
  certified_open hs A f hf hℓ hl (coverPos (box (Fin s) d) f) (cover_zero _ f)
    (canonical P f) (cover_expands _ f) rfl
    ⟨testDegree (boxTests f),le_rfl,testDegree_bound _⟩

theorem canonical_centers (F : Fin P → MvPolynomial μ K)
    (hd : ∀ b i, degreeOf i (F b) ≤ d)
    (f : ι → Test (Local s d) K) (hf : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s)
    (hl : ExactLifts (coefficients d 0 F) f) :
    HoldsOpen (fun c => s < Fintype.card μ →
      Certified (canonical P f) (coefficients d c F)) := by
  by_cases hs : s < Fintype.card μ
  · apply (canonical_open hs _ f hf hℓ hl).mono
    intro r hr _
    rw [moved_coefficients _ _ _ hd, add_zero] at hr
    exact hr
  · exact ⟨1,one_ne_zero,fun _ _ h => False.elim (hs h)⟩

end WSlope.Global

end

/-!
# All sparse relations for one parameter map

For each embedding of ℓ coordinates, the dimension count supplies a
nonzero multiaffine relation. Injective renaming lifts it to the entire
coefficient box, with zero individual degrees off the selected set.
The resulting equations hold under every specialization of the parameters.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {ℓ u : Nat} {σ τ K R : Type} [Field K] [CommRing R]

abbrev Index (ℓ : Nat) (σ : Type) := Fin ℓ ↪ σ

def Vanishes (g : σ → MvPolynomial τ K) (f : Index ℓ σ → Test σ K) : Prop :=
  ∀ a, MvPolynomial.eval₂Hom C g (f a) = 0

theorem Vanishes.specialize {g : σ → MvPolynomial τ K} {f : Index ℓ σ → Test σ K}
    (h : Vanishes g f) (φ : K →+* R) (z : τ → R) (a : Index ℓ σ) :
    MvPolynomial.eval₂Hom φ (MvPolynomial.eval₂Hom φ z ∘ g) (f a) = 0 := by
  have he := congrArg (MvPolynomial.eval₂Hom φ z) (h a)
  have hc : (MvPolynomial.eval₂Hom φ z).comp C = φ :=
    RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ _
  rw [map_zero, MvPolynomial.map_eval₂Hom, hc] at he
  exact he

theorem outside_degree (t : Index ℓ σ) (p : MvPolynomial (Fin ℓ) K)
    (i : σ) (hi : i ∉ Set.range t) : degreeOf i (rename t p) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  by_contra hn
  have hv : i ∈ (rename t p).vars := (MvPolynomial.mem_vars i).mpr
    ⟨m,hm,Finsupp.mem_support_iff.mpr (fun hz => hn hz.le)⟩
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename t p hv)
  exact hi ⟨x,he⟩

theorem sparse_relations [Fintype τ] (g : σ → MvPolynomial τ K)
    (hd : ∀ i, (g i).totalDegree ≤ u)
    (hc : (Fintype.card τ + u * ℓ).choose (u * ℓ) < 2 ^ ℓ) :
    ∃ f : Index ℓ σ → Test σ K, SparseFamily f ℓ ∧ Vanishes g f := by
  have ht : ∀ t : Index ℓ σ, ∃ p : MvPolynomial (Fin ℓ) K,
      (∀ i, degreeOf i p ≤ 1) ∧ p ≠ 0 ∧ aeval (g ∘ t) p = 0 :=
    fun t => Weighted.Count.relation_multiaffine (u := u) (g ∘ t) (fun i => hd (t i))
      (by simpa only [Fintype.card_fin] using hc)
  choose p hp hn hz using ht
  refine ⟨fun t => rename t (p t),⟨?_,?_⟩,?_⟩
  · intro t he
    exact hn t (MvPolynomial.rename_injective t t.injective (he.trans (map_zero _).symm))
  · intro t
    refine ⟨t,?_,outside_degree t (p t)⟩
    intro i
    by_cases hi : i ∈ Set.range t
    · obtain ⟨j,rfl⟩ := hi
      rw [degreeOf_rename_of_injective t.injective]
      exact hp t j
    · rw [outside_degree t (p t) i hi]
      exact Nat.zero_le _
  · intro t
    simp only [MvPolynomial.eval₂Hom_rename]
    specialize hz t
    rw [MvPolynomial.aeval_eq_eval₂Hom] at hz
    exact hz

end WSlope.Param

end

/-!
# Parameter degrees of local determinant coordinates

In the nested polynomial ring K[z][y], track total degree in the parameters
z separately from the local perturbation variables y. A determinant of
size k whose entries have parameter degree at most one has every y
coefficient of parameter degree at most k.
-/

noncomputable section

namespace WSlope.Param

open MvPolynomial

variable {σ τ ι K : Type} [Field K] {a b : Nat}

abbrev Nested (τ σ K : Type) [Field K] := MvPolynomial σ (MvPolynomial τ K)

def Bounded (p : Nested τ σ K) (a : Nat) : Prop :=
  ∀ m, (coeff m p).totalDegree ≤ a

theorem boundC {p : MvPolynomial τ K} (h : p.totalDegree ≤ a) :
    Bounded (C p : Nested τ σ K) a := by
  classical
  intro m
  rw [coeff_C]
  split
  · exact h
  · simp

theorem boundX (x : σ) : Bounded (X x : Nested τ σ K) 0 := by
  classical
  intro m
  rw [coeff_X']
  split <;> simp

theorem boundInt (z : ℤ) : Bounded (z : Nested τ σ K) 0 := by
  have h : C (C (z : K)) = (z : Nested τ σ K) := by simp
  rw [← h]
  exact boundC (by rw [totalDegree_C])

theorem Bounded.add {p q : Nested τ σ K} (hp : Bounded p a) (hq : Bounded q a) :
    Bounded (p+q) a := by
  intro m
  rw [coeff_add]
  exact (totalDegree_add _ _).trans (max_le (hp m) (hq m))

theorem Bounded.mul {p q : Nested τ σ K} (hp : Bounded p a) (hq : Bounded q b) :
    Bounded (p*q) (a+b) := by
  classical
  intro m
  rw [coeff_mul]
  apply totalDegree_finsetSum_le
  intro n _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp n.1) (hq n.2))

theorem bound_product (s : Finset ι) (f : ι → Nested τ σ K)
    (h : ∀ i, Bounded (f i) 1) :
    Bounded (∏ i ∈ s, f i) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.card_empty]
      simpa using (boundInt (τ := τ) (σ := σ) (K := K) 1)
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm]
      exact ih.mul (h i)

theorem bound_det [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Nested τ σ K))
    (h : ∀ i j, Bounded (M i j) 1) :
    Bounded M.det (Fintype.card ι) := by
  intro m
  rw [Matrix.det_apply', coeff_sum]
  apply totalDegree_finsetSum_le
  intro p _
  have hh := bound_product Finset.univ (fun i => M (p i) i) (fun i => h _ _)
  have he := (boundInt (τ := τ) (σ := σ) (K := K) (Equiv.Perm.sign p)).mul hh m
  rw [Nat.zero_add, Finset.card_univ] at he
  exact he

end WSlope.Param

end

/-!
# The compressed determinant map

One scalar and (sd)² matrix entries form the parameter space. Its
specialization at (λ,C) is the local polynomial λ det(I + C Y),
where Y is diagonal with each of the s local variables repeated d times.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {s d ℓ : Nat} {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev Slot (s d : Nat) := Fin s × Fin d
abbrev Coord (s d : Nat) := Option (Slot s d × Slot s d)

def smallMatrix (z : Coord s d → R) :
    Matrix (Slot s d) (Slot s d) (MvPolynomial (Fin s) R) :=
  Matrix.of fun i j => (if i = j then 1 else 0) + C (z (some (i,j))) * X j.1

def reduced (z : Coord s d → R) : MvPolynomial (Fin s) R :=
  C (z none) * (smallMatrix z).det

def model (s d : Nat) (K : Type) [Field K] (a : Local s d) :
    MvPolynomial (Coord s d) K :=
  coeff (box (Fin s) d a) (reduced X)

theorem model_degree (a : Local s d) :
    (model s d K a).totalDegree ≤ 1 + s*d := by
  have h : ∀ i j, Bounded (smallMatrix (X : Coord s d → MvPolynomial (Coord s d) K) i j) 1 := by
    intro i j
    rw [smallMatrix, Matrix.of_apply]
    apply Bounded.add
    · split <;> intro m
      · rw [coeff_one]
        split <;> simp
      · simp
    · exact (boundC (le_of_eq (totalDegree_X _))).mul (boundX _)
  have hd := bound_det _ h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hd
  exact (boundC (le_of_eq (totalDegree_X none))).mul hd _

theorem map_reduced (φ : R →+* S) (z : Coord s d → R) :
    MvPolynomial.map φ (reduced z) = reduced (φ ∘ z) := by
  rw [reduced, reduced, map_mul, MvPolynomial.map_C, RingHom.map_det]
  congr 2
  apply Matrix.ext
  intro i j
  change MvPolynomial.map φ (smallMatrix z i j) = _
  simp [smallMatrix, apply_ite]

theorem model_at (φ : K →+* R) (z : Coord s d → R) (a : Local s d) :
    MvPolynomial.eval₂Hom φ z (model s d K a) =
      coeff (box (Fin s) d a) (reduced z) := by
  have he : MvPolynomial.eval₂Hom φ z ∘ X = z :=
    funext fun i => MvPolynomial.eval₂Hom_X' _ _ _
  rw [model, ← MvPolynomial.coeff_map, map_reduced, he]

def Count (s d ℓ : Nat) : Prop :=
  (1 + (s*d)*(s*d) + (1+s*d)*ℓ).choose ((1+s*d)*ℓ) < 2 ^ ℓ

theorem universal (K : Type) [Field K] (hc : Count s d ℓ) :
    ∃ f : Index ℓ (Local s d) → Test (Local s d) K,
      SparseFamily f ℓ ∧ Vanishes (model s d K) f := by
  apply sparse_relations _ model_degree
  have ht : Fintype.card (Coord s d) = 1 + (s*d)*(s*d) := by
    simp [Coord, Slot, add_comm]
  rw [ht]
  exact hc

end WSlope.Param

end

/-!
# Packing all bounded-rank perturbations into sd columns

A factorization of width rank(A) is padded with zeroes to width d.
Concatenating the blocks gives the pencil M+U Y V, where Y contains
the d repetitions of each local variable.
-/

noncomputable section

namespace WSlope.Param

open MvPolynomial WScaling.Polynomial

variable {N s d : Nat} {K : Type} [Field K]

theorem factor_pad (A : Square N K) (ha : A.rank ≤ d) :
    ∃ U : Matrix (Fin N) (Fin d) K, ∃ V : Matrix (Fin d) (Fin N) K, A = U*V := by
  classical
  obtain ⟨U,V,hu⟩ := factor_width A
  let e := Fin.castLEEmb ((width_eq_rank A).le.trans ha)
  let U' : Matrix (Fin N) (Fin d) K := Matrix.of fun i => Function.extend e (U i) 0
  let V' : Matrix (Fin d) (Fin N) K := Matrix.of fun j => Function.extend e V 0 j
  refine ⟨U',V',?_⟩
  apply Matrix.ext
  intro i j
  have he := congrArg (fun M : Square N K => M i j) hu
  refine he.trans ?_
  dsimp only
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_of_injective e e.injective
  · intro k hk
    have hz : U' i k = 0 := Function.extend_apply' (U i) (0 : Fin d → K) k hk
    rw [hz, zero_mul]
  · intro k
    have hx : U' i (e k) = U i k := e.injective.extend_apply (U i) 0 k
    have hy : V' (e k) = V k := e.injective.extend_apply V 0 k
    rw [hx, hy]

def localDiagonal (s d : Nat) (K : Type) [Field K] :
    Matrix (Slot s d) (Slot s d) (MvPolynomial (Fin s) K) :=
  Matrix.diagonal fun j => X j.1

theorem pencil_blocks (A : Fin s → Square N K) (ha : ∀ i, (A i).rank ≤ d) :
    ∃ U : Matrix (Fin N) (Slot s d) K, ∃ V : Matrix (Slot s d) (Fin N) K,
      ∀ M : Square N K, pencil M A =
        M.map C + U.map C * localDiagonal s d K * V.map C := by
  choose u v huv using fun i => factor_pad (A i) (ha i)
  let U := Matrix.of fun (i : Fin N) (j : Slot s d) => u j.1 i j.2
  let V := Matrix.of fun (i : Slot s d) (j : Fin N) => v i.1 i.2 j
  refine ⟨U,V,?_⟩
  intro M
  rw [pencil_eq]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply, Matrix.map_apply, huv k, Matrix.mul_apply, map_sum, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [localDiagonal, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, map_mul]
  simp only [U,V,Matrix.of_apply]
  ring

end WSlope.Param

end

/-!
# The Schur compression of local determinants

At a nonsingular center M, a scalar multiple of the determinant of the
full rank-bounded pencil is exactly a specialization of the small
parameter model. The small matrix is V M⁻¹ U and its scalar is λ det M.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling.Polynomial

variable {N s d ℓ : Nat} {K F : Type} [Field K] [Field F]

def assigned (a : F) (B : Matrix (Slot s d) (Slot s d) F) : Coord s d → F
  | none => a
  | some (i,j) => B i j

theorem reduced_assigned (a : F) (B : Matrix (Slot s d) (Slot s d) F) :
    reduced (assigned a B) =
      C a * (1 + B.map C * localDiagonal s d F).det := by
  have he : smallMatrix (assigned a B) = 1 + B.map C * localDiagonal s d F := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply, Matrix.one_apply, localDiagonal, Matrix.mul_diagonal]
    rfl
  rw [reduced, he]
  rfl

theorem det_update {I J R : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [CommRing R] (M : Matrix I I R) [Invertible M]
    (B : Matrix I J R) (V : Matrix J I R) :
    (M + B*V).det = M.det * (1 + V * ⅟M * B).det := by
  have he := Matrix.det_fromBlocks₁₁ M (-B) V (1 : Matrix J J R)
  rw [Matrix.det_fromBlocks_one₂₂, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_neg,
    sub_neg_eq_add] at he
  exact he

theorem compressed (M : Square N F) [Invertible M] (c : F)
    (U : Matrix (Fin N) (Slot s d) F) (V : Matrix (Slot s d) (Fin N) F) :
    C c * (M.map C + U.map C * localDiagonal s d F * V.map C).det =
      reduced (assigned (c*M.det) (V * ⅟M * U)) := by
  let ψ : F →+* MvPolynomial (Fin s) F := C
  letI : Invertible (ψ.mapMatrix M) := Invertible.map ψ.mapMatrix M
  change ψ c * (ψ.mapMatrix M + U.map ψ * localDiagonal s d F * V.map ψ).det = _
  rw [det_update, reduced_assigned, map_mul, ← mul_assoc, ← (RingHom.map_det ψ M)]
  have hinv : ⅟(ψ.mapMatrix M) = (⅟M).map ψ := (map_invOf ψ.mapMatrix M).symm
  rw [hinv, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc]

theorem pencil_specializes (M : Square N F) (hm : M.det ≠ 0) (c : F)
    (A : Fin s → Square N F) (ha : ∀ i, (A i).rank ≤ d) :
    ∃ z : Coord s d → F, C c * (pencil M A).det = reduced z := by
  letI := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hm)
  obtain ⟨U,V,h⟩ := pencil_blocks A ha
  rw [h]
  exact ⟨_,compressed M c U V⟩

theorem local_equation (φ : K →+* F) (M : Square N F) (hm : M.det ≠ 0) (c : F)
    (A : Fin s → Square N F) (ha : ∀ i, (A i).rank ≤ d)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f)
    (a : Index ℓ (Local s d)) :
    MvPolynomial.eval₂Hom φ (fun u => coeff (box (Fin s) d u) (C c * (pencil M A).det))
      (f a) = 0 := by
  obtain ⟨z,he⟩ := pencil_specializes M hm c A ha
  have hx : (fun u => coeff (box (Fin s) d u) (reduced z)) =
      MvPolynomial.eval₂Hom φ z ∘ model s d K := funext fun u => (model_at φ z u).symm
  rw [he,hx]
  exact hf.specialize φ z a

end WSlope.Param

end

/-!
# Restriction of a shifted global pencil to a local block

Setting unused displacement variables to zero retains precisely the
global coefficients indexed by zero extension of the small exponents.
After translation the local constant matrix is the actual pencil value.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling.Polynomial

variable {N m s d : Nat} {F : Type} [Field F]

def restrictTo (e : Block s (Fin m)) :
    MvPolynomial (Fin m) F →+* MvPolynomial (Fin s) F :=
  MvPolynomial.eval₂Hom C (extendBlock e X)

theorem restrict_rename (e : Block s (Fin m)) (p : MvPolynomial (Fin s) F) :
    restrictTo e (rename e p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restrictTo]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp, rename_X]
      simp [restrictTo]

theorem restrict_coeff (e : Block s (Fin m)) (p : MvPolynomial (Fin m) F)
    (n : Fin s →₀ Nat) :
    coeff n (restrictTo e p) = coeff (Finsupp.mapDomain e n) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add]
  | monomial v c =>
      by_cases hv : (v.support : Set (Fin m)) ⊆ Set.range e
      · let w := Finsupp.comapDomain e v (e.injective.injOn)
        have he : rename e (monomial w c) = monomial v c := by
          rw [rename_monomial, Finsupp.mapDomain_comapDomain e e.injective v hv]
        rw [← he, restrict_rename, coeff_rename_mapDomain _ e.injective]
      · obtain ⟨i,hi,hout⟩ := Set.not_subset.mp hv
        have hne : v ≠ Finsupp.mapDomain e n := by
          intro he
          apply Finsupp.mem_support_iff.mp hi
          rw [he, Finsupp.mapDomain_notin_range _ _ hout]
        have hz : restrictTo e (monomial v c) = 0 := by
          unfold restrictTo
          apply MvPolynomial.eval₂Hom_eq_zero
          intro w hw
          rw [coeff_monomial] at hw
          by_cases h : v = w
          · subst w
            exact ⟨i,hi,extendBlock_zero e X hout⟩
          · exact False.elim (hw (if_neg h))
        rw [hz, coeff_zero, coeff_monomial, if_neg hne]

def atBlock (e : Block s (Fin m)) (θ : Fin m → F) :
    MvPolynomial (Fin m) F →+* MvPolynomial (Fin s) F :=
  (restrictTo e).comp (WeightedCube.shift θ)

theorem atBlock_coeff (e : Block s (Fin m)) (θ : Fin m → F)
    (p : MvPolynomial (Fin m) F) (u : Local s d) :
    coeff (box (Fin s) d u) (atBlock e θ p) =
      coeff (box (Fin m) d (insertLocal e u)) (WeightedCube.shift θ p) := by
  rw [atBlock, RingHom.comp_apply, restrict_coeff, box_insertLocal]

@[simp] theorem atBlock_C (e : Block s (Fin m)) (θ : Fin m → F) (c : F) :
    atBlock e θ (C c) = C c := by
  simp [atBlock, restrictTo]

@[simp] theorem atBlock_X (e : Block s (Fin m)) (θ : Fin m → F) (i : Fin m) :
    atBlock e θ (X i) = extendBlock e X i + C (θ i) := by
  simp [atBlock, restrictTo, WeightedCube.shift]

theorem atBlock_entry (e : Block s (Fin m)) (θ : Fin m → F)
    (c : F) (a : Fin m → F) :
    atBlock e θ (WScaling.Polynomial.entry c a) =
      WScaling.Polynomial.entry (c + ∑ i, θ i * a i) (a ∘ e) := by
  have he : (∑ i, extendBlock e X i * C (a i)) =
      ∑ j, X j * C (a (e j)) := by
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      rw [extendBlock_zero e _ hi, zero_mul]
    · intro j
      rw [extendBlock_apply]
  simp only [WScaling.Polynomial.entry, map_add, map_sum, map_mul, atBlock_X, atBlock_C,
    add_mul, Finset.sum_add_distrib, he, Function.comp_apply]
  ring

theorem atBlock_pencil (e : Block s (Fin m)) (θ : Fin m → F)
    (M : Square N F) (A : Fin m → Square N F) :
    (atBlock e θ).mapMatrix (pencil M A) = pencil (WScaling.Polynomial.affine M A θ) (A ∘ e) := by
  apply Matrix.ext
  intro i j
  exact atBlock_entry e θ (M i j) (fun k => A k i j)

theorem atBlock_det (e : Block s (Fin m)) (θ : Fin m → F)
    (M : Square N F) (A : Fin m → Square N F) (c : F) :
    atBlock e θ (C c * (pencil M A).det) = C c * (pencil (WScaling.Polynomial.affine M A θ) (A ∘ e)).det := by
  rw [map_mul, atBlock_C, RingHom.map_det, atBlock_pencil]

end WSlope.Param

end

/-!
# Local determinant relations at all centers

An equation obtained with the inverse matrix holds identically at singular
centers as well. Its product with the determinant vanishes at every point.
Over an infinite field this product is the zero polynomial, and the
nonzero determinant factor can be cancelled.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling.Polynomial

variable {N s d ℓ m : Nat} {K F R S : Type} [Field K] [Field F] [CommRing R] [CommRing S]

def blockCoeffs (d : Nat) (e : Block s (Fin m)) (p : MvPolynomial (Fin m) R)
    (θ : Fin m → R) (u : Local s d) : R :=
  coeff (box (Fin m) d (insertLocal e u)) (WeightedCube.shift θ p)

theorem map_blockCoeffs (φ : R →+* S) (e : Block s (Fin m)) (p : MvPolynomial (Fin m) R)
    (θ : Fin m → R) :
    φ ∘ blockCoeffs d e p θ = blockCoeffs d e (MvPolynomial.map φ p) (φ ∘ θ) := by
  funext u
  rw [Function.comp_apply, blockCoeffs, ← MvPolynomial.coeff_map, WeightedCube.map_shift]
  rfl

def formalTest (φ : K →+* F) (e : Block s (Fin m)) (p : MvPolynomial (Fin m) F)
    (g : Test (Local s d) K) : MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂Hom (C.comp φ) (blockCoeffs d e (MvPolynomial.map C p) X) g

theorem formalTest_value (φ : K →+* F) (e : Block s (Fin m)) (p : MvPolynomial (Fin m) F)
    (g : Test (Local s d) K) (θ : Fin m → F) :
    MvPolynomial.eval θ (formalTest φ e p g) =
      MvPolynomial.eval₂Hom φ (blockCoeffs d e p θ) g := by
  have he : (MvPolynomial.eval θ).comp C = RingHom.id F :=
    RingHom.ext fun a => MvPolynomial.eval_C a
  have hc : (MvPolynomial.eval θ).comp (C.comp φ) = φ :=
    RingHom.ext fun a => MvPolynomial.eval_C (φ a)
  have hx : MvPolynomial.eval θ ∘ X = θ := funext MvPolynomial.eval_X
  have hb := map_blockCoeffs (d := d) (MvPolynomial.eval θ) e (MvPolynomial.map C p) X
  rw [MvPolynomial.map_map, he, MvPolynomial.map_id, hx] at hb
  rw [formalTest, MvPolynomial.map_eval₂Hom, hc]
  exact MvPolynomial.eval₂Hom_congr rfl hb rfl

theorem equation_regular (φ : K →+* F) (e : Block s (Fin m))
    (M : Square N F) (A : Fin m → Square N F) (ha : ∀ i, (A i).rank ≤ d)
    (c : F) (θ : Fin m → F) (hm : MvPolynomial.eval θ (pencil M A).det ≠ 0)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f)
    (a : Index ℓ (Local s d)) :
    MvPolynomial.eval θ (formalTest φ e (C c * (pencil M A).det) (f a)) = 0 := by
  rw [formalTest_value]
  rw [eval_pencil_det] at hm
  have hb : blockCoeffs d e (C c * (pencil M A).det) θ =
      fun u => coeff (box (Fin s) d u)
        (C c * (pencil (WScaling.Polynomial.affine M A θ) (A ∘ e)).det) := by
    funext u
    rw [blockCoeffs, ← atBlock_coeff, atBlock_det]
  rw [hb]
  exact local_equation φ _ hm c (A ∘ e) (fun i => ha (e i)) hf a

theorem equation_all [Infinite F] (φ : K →+* F) (e : Block s (Fin m))
    (M : Square N F) (A : Fin m → Square N F) (ha : ∀ i, (A i).rank ≤ d)
    (c : F) (hdet : (pencil M A).det ≠ 0)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f)
    (a : Index ℓ (Local s d)) (θ : Fin m → F) :
    MvPolynomial.eval₂Hom φ (blockCoeffs d e (C c * (pencil M A).det) θ) (f a) = 0 := by
  let g := formalTest φ e (C c * (pencil M A).det) (f a)
  have hh : (pencil M A).det * g = 0 := by
    apply MvPolynomial.funext
    intro r
    rw [map_mul, map_zero]
    by_cases hz : MvPolynomial.eval r (pencil M A).det = 0
    · rw [hz,zero_mul]
    · exact mul_eq_zero.mpr (Or.inr (equation_regular φ e M A ha c r hz hf a))
  have hg := (mul_eq_zero.mp hh).resolve_left hdet
  rw [← formalTest_value]
  exact (congrArg (MvPolynomial.eval θ) hg).trans (map_zero _)

end WSlope.Param

end

/-!
# Slicing the actual polynomial determinant in the precision variable

The low coefficient layers commute with translation by a constant vector.
Every observed block therefore has an exact polynomial lift, including the
orders that have been discarded from the sparse state.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {N m s d P : Nat} {μ σ K F : Type} [Field K] [Field F]

def layer (p : MvPolynomial μ (Polynomial K)) (k : Nat) : MvPolynomial μ K :=
  ∑ v ∈ p.support, monomial v ((coeff v p).coeff k)

def layers (P : Nat) (p : MvPolynomial μ (Polynomial K)) (b : Fin P) : MvPolynomial μ K :=
  layer p b.val

theorem layer_coeff (p : MvPolynomial μ (Polynomial K)) (k : Nat) (v : μ →₀ Nat) :
    coeff v (layer p k) = (coeff v p).coeff k := by
  classical
  rw [layer, coeff_sum, Finset.sum_eq_single v]
  · rw [coeff_monomial, if_pos rfl]
  · intro w _ hw
    rw [coeff_monomial, if_neg hw]
  · intro hv
    have he : coeff v p = 0 := not_not.mp fun h => hv (mem_support_iff.mpr h)
    rw [he, Polynomial.coeff_zero, map_zero, coeff_zero]

theorem layer_add (p q : MvPolynomial μ (Polynomial K)) (k : Nat) :
    layer (p+q) k = layer p k + layer q k := by
  apply MvPolynomial.ext
  intro v
  rw [layer_coeff, coeff_add, Polynomial.coeff_add, coeff_add, layer_coeff, layer_coeff]

theorem layer_product (q : Polynomial K) (p : MvPolynomial μ K) (k : Nat) :
    layer (C q * MvPolynomial.map Polynomial.C p) k = C (q.coeff k) * p := by
  apply MvPolynomial.ext
  intro v
  rw [layer_coeff, coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coeff_mul_C, coeff_C_mul]

theorem layer_shift (θ : μ → K) (p : MvPolynomial μ (Polynomial K)) (k : Nat) :
    layer (WeightedCube.shift (Polynomial.C ∘ θ) p) k = WeightedCube.shift θ (layer p k) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, layer_add, hp, hq, layer_add, map_add]
  | monomial v c =>
      have he : monomial v c = C c * MvPolynomial.map Polynomial.C (monomial v (1 : K)) := by
        rw [MvPolynomial.map_monomial, map_one, C_mul_monomial, mul_one]
      rw [he, map_mul, WeightedCube.shift_C, ← WeightedCube.map_shift,
        layer_product, layer_product, map_mul, WeightedCube.shift_C]

theorem layer_degree (φ : Polynomial K →+* F) (hφ : Function.Injective φ)
    (p : MvPolynomial μ (Polynomial K)) (k : Nat) (i : μ) :
    degreeOf i (layer p k) ≤ degreeOf i (MvPolynomial.map φ p) := by
  apply degreeOf_le_iff.mpr
  intro v hv
  apply monomial_le_degreeOf
  apply mem_support_iff.mpr
  rw [MvPolynomial.coeff_map]
  intro hz
  have he := hφ (hz.trans (map_zero φ).symm)
  exact mem_support_iff.mp hv (by rw [layer_coeff, he, Polynomial.coeff_zero])

theorem trunc_coeff (slice : Slice P σ K) (x : σ) (b : Fin P) :
    (truncSeries slice x).coeff b.val = slice b x := by
  rw [truncSeries, Polynomial.finset_sum_coeff, Fintype.sum_eq_single b,
    Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  intro a ha
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => ha (Fin.ext h.symm))]

theorem lift_levels (slice : Slice P σ K) (h : σ → Polynomial K)
    (hc : ∀ x (b : Fin P), (h x).coeff b.val = slice b x) :
    ∃ D : σ → Tail K, fullSlice slice D = h := by
  have hd : ∀ x, ∃ q : Polynomial K, h x - truncSeries slice x = Polynomial.X ^ P * q := by
    intro x
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    rw [Polynomial.coeff_sub, hc x ⟨k,hk⟩, trunc_coeff slice x ⟨k,hk⟩, sub_self]
  choose q hq using hd
  refine ⟨constantTail q,?_⟩
  funext x
  rw [full_series, Pi.add_apply]
  change truncSeries slice x + Polynomial.X ^ P * (constantTail q x).map
    Polynomial.constantCoeff = h x
  rw [constantTail_map, ← hq, add_sub_cancel]

theorem block_lift (P d : Nat) (p : MvPolynomial (Fin m) (Polynomial K))
    (hd : ∀ b i, degreeOf i (layers P p b) ≤ d) (e : Block s (Fin m)) (θ : Fin m → K) :
    ∃ D : Local s d → Tail K,
      fullSlice (centerPart e (observe s (moved (coefficients d 0 (layers P p)) θ))) D =
        blockCoeffs d e p (Polynomial.C ∘ θ) := by
  rw [moved_coefficients _ _ _ hd, add_zero]
  apply lift_levels
  intro u b
  change (coeff (box (Fin m) d (insertLocal e u))
      (WeightedCube.shift (Polynomial.C ∘ θ) p)).coeff b.val =
    coeff (box (Fin m) d (insertLocal e u)) (WeightedCube.shift θ (layer p b.val))
  rw [← layer_coeff, layer_shift]

end WSlope.Param

end
