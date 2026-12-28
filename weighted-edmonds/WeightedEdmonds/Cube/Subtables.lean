import WeightedEdmonds.Cube.Series
import WeightedEdmonds.Valuation.Rows

/-!
# Full precision on an integer mesh

The monomial test basis and its row-degree sum are provided here. The
ambient coefficients and center coordinates need only lie in the original
discrete subfield. No hypothesis on a selected optimal minor is needed.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table
open scoped Classical

variable {Ω L Γ I : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (A R : Finset Ω) (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L)

theorem samples_over (E : Subfield L) (hp : Over E p) (hb : ∀ i, b i ∈ E)
    (i : Rows A n ⊕ A) : Over E (samples A R n b p i) := by
  cases i with
  | inl j =>
    apply Over.of_coeff
    exact Spectrum.joint_in_ring A R b p E.toSubring hb hp.coeff_mem (exponent A n j)
  | inr j =>
    let c := fun i => (⟨b i,hb i⟩ : E)
    exact ⟨point (active R) c j.val,map_point E.subtype _ _ _⟩

def supportSet (I : Type) (B : ℕ) : Set (I →₀ ℕ) := {d | d.sum (fun _ e => e) ≤ B}

def testBasis (L I : Type) [Field L] (B : ℕ) :
    Basis (supportSet I B) L (restrictTotalDegree I L B) := std L _

def testFinite (I : Type) [Fintype I] (B : ℕ) : Fintype (supportSet I B) :=
  Fintype.ofEquiv _ ((Weighted.Count.padEquiv I B).trans (Sym.equivNatSum (Option I) B).symm).symm

theorem test_fields (E : Subfield L) (B : ℕ) (i : supportSet I B) :
    Over E (testBasis L I B i).val := Over.std_basis _ i

theorem test_slope (L I : Type) [Field L] [Fintype I] (B : ℕ) [Fintype (supportSet I B)] :
    (∑ i, (testBasis L I B i).val.totalDegree) ≤ (Fintype.card I+B).choose B * B := by
  have h (i : supportSet I B) : (testBasis L I B i).val.totalDegree ≤ B :=
    (mem_restrictTotalDegree _ _ _).mp (testBasis L I B i).property
  have h₀ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Module.finrank_eq_card_basis (testBasis L I B),Weighted.Count.finrank_total] at h₀
  exact h₀

end WeightedCube.Carrier

end

/-!
# Equality at the original precision and all coarser scales

The penultimate endpoint, the last sample, and the final endpoint are
three consecutive half-steps. The supplied mesh theorem propagates a
common winning minor through this interval. Applying that result to the
actual global and reference observations gives the desired equality.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment

open MvPolynomial Module Weighted.Gauss Weighted.Falling
open scoped Classical

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω]
    {P : Plan Ω L Γ k α ι} (U : P.Assignment)

structure LastInterval (K : ℕ) where
  E : Subfield L
  powers : Over E P.p
  centers : ∀ c, P.allowed c → ∀ i, c i ∈ E
  H : ℕ
  cap : ∀ A : Finset Ω, A.card ≤ K →
    (Fintype.card (Rows A P.n ⊕ A) + U.degree A.card).choose (U.degree A.card) * U.degree A.card ≤ H
  ρ : Γ
  discrete : Mesh.Discrete P.u E H.factorial ρ
  pos : 0 < ρ
  small : ρ < 1
  q : ℤ
  left : L
  step₁ : P.u left = ρ ^ (2*q)
  step₂ : P.u P.s = ρ ^ (2*q+2)
  count : ℕ
  nonempty : 0 < count
  middle : P.u (U.scale count) = ρ ^ (2*q+1)

variable [Fintype Ω]

def Full (y : State Ω L α) (A : Finset Ω) : Prop :=
  ∀ t : L, P.u P.s ≤ P.u t → ∀ f : MvPolynomial (Rows A P.n ⊕ A) L,
    norm P.u (aeval (noisy (samples A (y.refs (U.idx A)) P.n y.center P.p) t) f) =
    norm P.u (aeval (noisy (samples A Finset.univ P.n y.center P.p) t) f)

variable {d s : ℕ} {C₀ j : ℕ → ℕ}

theorem full (M : U.LastInterval (j 0)) (y : State Ω L α) (hy : P.Legal y)
    (hj : Monotone j) (W : Weighted.Falling.Rows.Data d s Ω C₀)
    (hc : W.P = M.count)
    (hr : (U.problem y).Ready (Weighted.Falling.Rows.sample hj W) P.width)
    (large : (Weighted.Falling.Rows.model d s j C₀ hj).cutoff ≤ P.width)
    (grow : ∀ i, j i + j i < j (i+1)) (A : Finset Ω) (ha : A.card ≤ j 0)
    (hb : Weighted.Chart.testDegree (Fintype.card (Rows A P.n ⊕ A)) P.n ≤ U.degree A.card) :
    U.Full y A := by
  let I := Rows A P.n ⊕ A
  let B := U.degree A.card
  letI : Fintype (supportSet I B) := testFinite I B
  have hs : P.u ((U.problem y).scale W.P) = M.ρ ^ (2*M.q+1) := by
    rw [hc]
    exact M.middle
  have hp : 0 < W.P := hc.symm ▸ M.nonempty
  exact integer_finest P.r (U.problem y) hj W P.width hr large grow A (testBasis L I B)
    rfl P.hn hp ha hb (test_fields M.E B)
    (samples_over A Finset.univ P.n y.center P.p M.E M.powers (M.centers _ hy.allowed))
    ((test_slope L I B).trans (M.cap A ha)) M.discrete M.pos M.small M.step₁ hs M.step₂

end WeightedCube.Carrier.Plan.Assignment

end

/-!
# Finite coordinates for any family of polynomial rows

Ordinary and nonconstant noise slots record coefficient pairs. If every
nonzero entry of a row is recorded, decoding its sampled matrix recovers
the entire row. A common finite coordinate set can be chosen for rows
over different coefficient fields.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift
open scoped Classical

variable {σ E J N L : Type} [Field L] (U : Slots σ E N)
    (S : Finset (σ →₀ ℕ))

abbrev Pair (σ E : Type) := (E →₀ ℕ) × (σ →₀ ℕ)

def address : S ⊕ N → Pair σ E
  | .inl d => (0,d.val)
  | .inr i => (U.w i,U.z i)

theorem entry (c : S ⊕ N) (p : MvPolynomial E (MvPolynomial σ L)) :
    coeff (U.address S c).2 (coeff (U.address S c).1 p) = U.sample c p := by
  cases c <;> rfl

def recorded (p : MvPolynomial E (MvPolynomial σ L)) : Prop :=
  ∀ e z, coeff z (coeff e p) ≠ 0 → ∃ c : S ⊕ N, U.address S c = (e,z)

def matrix (p : J → MvPolynomial E (MvPolynomial σ L)) : Matrix J (S ⊕ N) L :=
  Matrix.of fun j c => U.sample c (p j)

variable [Fintype N]

theorem unpack_outside (M : Matrix J (S ⊕ N) L) (j : J) (e : E →₀ ℕ) (z : σ →₀ ℕ)
    (h : ¬ ∃ c : S ⊕ N, U.address S c = (e,z)) :
    coeff z (coeff e (unpack (U.basis L) M j)) = 0 := by
  by_cases he : e = 0
  · subst e
    have hn : z ∉ S := fun hz => h ⟨Sum.inl ⟨z,hz⟩,rfl⟩
    rw [U.constant_unpack,coeff_ordinary,dif_neg hn]
  · rw [unpack,coeff_add,coeff_C,if_neg (Ne.symm he),zero_add,coeff_sum,coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul,basis,coeff_monomial]
    split
    · next hi =>
      have hz : U.z i ≠ z := fun hh => h ⟨Sum.inr i,Prod.ext hi hh⟩
      rw [coeff_C_mul,coeff_monomial,if_neg hz,mul_zero]
    · rw [mul_zero,coeff_zero]

theorem decode_matrix (p : J → MvPolynomial E (MvPolynomial σ L)) (j : J)
    (h : U.recorded S (p j)) :
    unpack (U.basis L) (U.matrix S p) j = p j := by
  apply MvPolynomial.ext
  intro e
  apply MvPolynomial.ext
  intro z
  by_cases hc : ∃ c : S ⊕ N, U.address S c = (e,z)
  · obtain ⟨c,he⟩ := hc
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change (U.address S c).1 = e at he₁
    change (U.address S c).2 = z at he₂
    rw [← he₁,← he₂,U.entry,U.entry,U.sample_unpack]
    rfl
  · rw [U.unpack_outside S _ _ _ _ hc]
    exact (not_ne_iff.mp (fun hn => hc (h e z hn))).symm

def active [Fintype J] (p : J → MvPolynomial E (MvPolynomial σ L)) : Finset (Pair σ E) :=
  Finset.univ.biUnion fun j => (p j).support.biUnion fun e =>
    (coeff e (p j)).support.image (fun z => (e,z))

def nonconstant (A : Finset (Pair σ E)) := A.filter (fun c => c.1 ≠ 0)

def fromPairs (A : Finset (Pair σ E)) : Slots σ E (nonconstant A) where
  w i := i.val.1
  z i := i.val.2
  nonzero i := (Finset.mem_filter.mp i.property).2
  unique _ _ h e := Subtype.ext (Prod.ext h e)

def constants (A : Finset (Pair σ E)) := A.image Prod.snd

theorem active_recorded [Fintype J] (p : J → MvPolynomial E (MvPolynomial σ L))
    {A : Finset (Pair σ E)} (h : active p ⊆ A) (j : J) :
    (fromPairs A).recorded (constants A) (p j) := by
  intro e z hz
  have he : coeff e (p j) ≠ 0 := fun he => hz (by rw [he,coeff_zero])
  have hm : (e,z) ∈ A := h (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨e,mem_support_iff.mpr he,
      Finset.mem_image.mpr ⟨z,mem_support_iff.mpr hz,rfl⟩⟩⟩)
  by_cases he₀ : e = 0
  · subst e
    exact ⟨Sum.inl ⟨z,Finset.mem_image.mpr ⟨_,hm,rfl⟩⟩,rfl⟩
  · exact ⟨Sum.inr ⟨(e,z),Finset.mem_filter.mpr ⟨hm,he₀⟩⟩,rfl⟩

end WeightedCube.NoiseFree.Slots

end

/-!
# The integrated sparse-search statement

This is a conditional theorem for an arbitrary polynomial with a fixed
individual degree bound and an integer mesh. The last premise supplies
the ordered row data and the two local implications for a terminal pair
with the prescribed auxiliary values. It does not assume sparsity,
a successful search, a witness, a bounded motion, or global equality.

All numerical moves are on the lifted grid. The score list, the number
of restarts, and the final equality for every precision through the
requested endpoint are consequences of the stated inputs.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open MvPolynomial Module Weighted.Gauss Weighted.Falling Spectrum

variable {Ω L Γ k α ι β F : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype β] [LinearOrder Ω] [Fintype Ω]
    [Field F] [Algebra F L] {P : Plan Ω L Γ k α ι}
    (V : Levels F L) (T : P.ListOfTests β) (U : P.Assignment)
    {d s : ℕ} {C₀ j : ℕ → ℕ} (hj : Monotone j)

def capacityBound (P : Plan Ω L Γ k α ι) :=
  ∑ i, finrank F (V.space (P.productLength i))

/-- The frozen and final centers use the same free sets. The hypotheses
on the auxiliary values are all numerical equalities at the final center. -/
structure ComparisonPoints (a y : State Ω L α) : Prop where
  frozen : P.Legal a
  first : P.Terminal a
  last : P.Legal y
  terminal : P.Terminal y
  same : y.refs = a.refs
  stable : Stable P.a a.refs a.center P.p P.s y.center P.u
  auxiliary : ∀ i, (T.tests a i).matchesReference a y

end WeightedCube.Carrier.Plan

end

/-!
# Full row rank for the monomial matrix with independent noise

An explicit left inverse of noisy evaluation first specializes the
ordinary variables to zero and translates and rescales each noise
variable. Thus a sampled linear relation on a complete set of columns
is already a scalar relation on distinct monomials.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift Carrier
open scoped Classical

variable {σ E J N L : Type} [Field L] (U : Slots σ E N)
    (S : Finset (σ →₀ ℕ))

theorem vanishes [Fintype J] (p : J → MvPolynomial E (MvPolynomial σ L))
    (h : ∀ j, U.recorded S (p j)) (c : J → L)
    (hc : ∑ j, c j • (U.matrix S p).row j = 0) :
    ∑ j, C (C (c j)) * p j = 0 := by
  apply MvPolynomial.ext
  intro e
  apply MvPolynomial.ext
  intro z
  rw [coeff_sum,coeff_sum,coeff_zero,coeff_zero]
  simp only [coeff_C_mul]
  by_cases he : ∃ i : S ⊕ N, U.address S i = (e,z)
  · obtain ⟨i,hi⟩ := he
    have he₁ : (U.address S i).1 = e := congrArg Prod.fst hi
    have he₂ : (U.address S i).2 = z := congrArg Prod.snd hi
    rw [← he₁,← he₂]
    simp only [U.entry]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc i
  · apply Finset.sum_eq_zero
    intro j _
    have hz : coeff z (coeff e (p j)) = 0 := by
      by_contra hn
      exact he (h j e z hn)
    rw [hz,mul_zero]

variable (s : L) (g : E → MvPolynomial σ L) (B : ℕ)

theorem evaluate_injective (hs : s ≠ 0) : Function.Injective (evaluate s g) := by
  let a := eval (0 : σ → L)
  let φ : MvPolynomial σ L →+* MvPolynomial E L := C.comp a
  let t : E → MvPolynomial E L := fun i => C s⁻¹ * (X i - φ (g i))
  have he : (eval₂Hom φ t).comp (evaluate s g) = RingHom.id _ := by
    ext i
    · simp [evaluate,φ,a]
    · simp only [RingHom.comp_apply,evaluate,eval₂Hom_X',map_add,map_mul,eval₂Hom_C,
        RingHom.id_apply]
      have hs' : φ (C s) = C s := by simp [φ,a]
      rw [hs',show t i = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,
        one_mul,add_sub_cancel]
  exact Function.LeftInverse.injective (g := eval₂Hom φ t)
    (fun p => DFunLike.congr_fun he p)

def monomials (j : supportSet E B) := evaluate s g (monomial j.val 1)

theorem independent [Fintype (supportSet E B)] (hs : s ≠ 0)
    (h : ∀ j, U.recorded S (monomials s g B j)) :
    LinearIndependent L (U.matrix S (monomials s g B)).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hm : ∑ j : supportSet E B, C (c j) * monomial j.val 1 = 0 := by
    apply evaluate_injective s g hs
    rw [map_zero,map_sum]
    simp only [map_mul,show ∀ a, evaluate s g (C a) = C (C a) from
      fun a => eval₂Hom_C _ _ _]
    exact U.vanishes S _ h c hc
  intro i
  have hv := congrArg (coeff i.val) hm
  rw [coeff_sum,coeff_zero,Finset.sum_eq_single i] at hv
  · simpa [coeff_C_mul,coeff_monomial] using hv
  · intro j _ hj
    rw [coeff_C_mul,coeff_monomial,if_neg (fun e => hj (Subtype.ext e)),mul_zero]
  · simp

variable [Fintype N]

theorem complete (h : ∀ j, U.recorded S (monomials s g B j)) :
    U.Complete (U.matrix S (monomials s g B)) s g B :=
  fun a ha => ⟨⟨a,ha⟩,U.decode_matrix S _ _ (h _)⟩

theorem achievable (h : ∀ j, U.recorded S (monomials s g B j)) (j : supportSet E B) :
    Achievable s g B (unpack (U.basis L) (U.matrix S (monomials s g B)) j) := by
  refine ⟨monomial j.val 1,?_,U.decode_matrix S _ _ (h _)⟩
  rw [totalDegree_monomial _ one_ne_zero]
  exact j.property

end WeightedCube.NoiseFree.Slots

end

/-!
# Price data for a concrete coefficient lift

This construction works over a trivially valued field F of constants.
The ambient lift is a finite linear combination of polynomials over F.
The generators include one and the noise scale. In the consecutive case
the lift is a polynomial in t through the precision exponent.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Spectrum
open scoped Classical

variable {Ω L Γ k α ι F J : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Field F] [Algebra F L]

def Observer.monomialBasis {n : ℕ} (a : Observer Ω L n) : Prop :=
  ∀ j, ∃ e, (a.v j).val = monomial e 1

def standardObserver (L : Type) [Field L] (n : ℕ) (A : Finset Ω) (B : ℕ) :
    Observer Ω L n where
  A := A
  B := B
  J := supportSet (Rows A n ⊕ A) B
  rows := testFinite _ B
  dec := Classical.typeDecidableEq _
  v := testBasis L _ B

theorem standard_monomials (n : ℕ) (A : Finset Ω) (B : ℕ) :
    (standardObserver L n A B).monomialBasis :=
  fun i => ⟨i.val,std_apply (supportSet _ B) i⟩

theorem standard_rows (n : ℕ) (A : Finset Ω) (B : ℕ) :
    Fintype.card (standardObserver L n A B).J =
      (Fintype.card (Rows A n ⊕ A)+B).choose B := by
  rw [← Module.finrank_eq_card_basis (standardObserver L n A B).v]
  exact Weighted.Count.finrank_total L _ B

theorem coefficients_over (V : Levels F L) (p : MvPolynomial Ω F) :
    V.Contains 0 (MvPolynomial.map (algebraMap F L) p) := by
  intro e
  rw [coeff_map]
  exact V.of_base _

variable [Fintype J]

def combination (g : J → L) (q : J → MvPolynomial Ω F) : MvPolynomial Ω L :=
  ∑ j, C (g j) * MvPolynomial.map (algebraMap F L) (q j)

theorem combination_mem (V : Levels F L) (g : J → L) (hg : ∀ j, g j ∈ V.space 1)
    (q : J → MvPolynomial Ω F) : V.Contains 1 (combination g q) :=
  V.sum _ _ fun j _ => (V.constant (hg j)).mul (coefficients_over V (q j))

namespace Plan

variable [Fintype α] [Fintype ι] [DecidableEq Ω] (P : Plan Ω L Γ k α ι)

structure ConstantData (F : Type) [Field F] [Algebra F L] : Prop where
  trivial : ∀ a : F, a ≠ 0 → P.u (algebraMap F L a) = 1
  allowed : ∀ b, P.allowed b → ∀ i, ∃ a : F, algebraMap F L a = b i
  basis : ∀ i, (P.a i).monomialBasis

theorem profile_from_lift (V : Levels F L) (h : P.ConstantData F) (hs : P.s ∈ V.space 1)
    (g : J → L) (hg : ∀ j, g j ∈ V.space 1) (q : J → MvPolynomial Ω F)
    (hq : norm P.u (combination g q - P.p) ≤ P.u P.s) :
    P.Profile V := by
  refine ⟨h.trivial,?_,?_,hs,_,combination_mem V g hg q,hq⟩
  · intro b hb i
    obtain ⟨a,he⟩ := h.allowed b hb i
    rw [← he]
    refine ⟨V.of_base _,?_⟩
    by_cases ha : a = 0
    · simp [ha]
    · exact (P.u.mem_integer_iff _).mpr (h.trivial _ ha).le
  · intro i j d
    obtain ⟨e,he⟩ := h.basis i j
    rw [he,coeff_monomial]
    split
    · exact V.one
    · exact Submodule.zero_mem _

theorem sparse_profile (h : P.ConstantData F) (g : J → L) (h₁ : ∃ j, g j = 1)
    (hs : ∃ j, g j = P.s) (q : J → MvPolynomial Ω F)
    (hq : norm P.u (combination g q - P.p) ≤ P.u P.s) :
    P.Profile (generated F g h₁) := by
  obtain ⟨j,hj⟩ := hs
  exact P.profile_from_lift _ h (hj ▸ generator F g j) g (generator F g) q hq

theorem series_profile (h : P.ConstantData F) (t : L) (N : ℕ) (hs : t^N = P.s)
    (q : Fin (N+1) → MvPolynomial Ω F)
    (hq : norm P.u (combination (powers t N) q - P.p) ≤ P.u P.s) :
    P.Profile (series F t N) :=
  P.sparse_profile h (powers t N) (powers_one t N) ⟨⟨N,Nat.lt_succ_self _⟩,hs⟩ q hq

end Plan

end WeightedCube.Carrier

end

/-!
# A normalized reduction for every sampled monomial table

Normalization chooses a minimum minor, lifts the normalized matrix to
the valuation ring and reduces its coefficients. The result represents
the original matrix and encodes the entire noise-independent space.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift Carrier
open scoped Classical

variable {σ E J N L K Γ : Type} [Field L] [Field K] [LinearOrder Γ]
    {S : Finset (σ →₀ ℕ)} {O : Subring L} (π : O →+* K) (ν : L → Γ)

def read (D : Matrix J (S ⊕ N) K) (j : J) : Row σ K N :=
  (ordinary D j,fun i => D j (.inr i))

theorem read_covers (D : Matrix J (S ⊕ N) K) : Covers S (read D) := by
  intro j d hd
  change coeff d (ordinary D j) = 0
  rw [coeff_ordinary,dif_neg hd]

theorem read_matrix (D : Matrix J (S ⊕ N) K) :
    D = codeMatrix S (read D) := by
  ext j i
  cases i with
  | inr a => rfl
  | inl a =>
    change D j (.inl a) = coeff a.val (ordinary D j)
    rw [coeff_ordinary,dif_pos a.property]

variable [Fintype N]

theorem representation [Fintype J] [DecidableEq J] (hν : Compares O.subtype ν)
    (M : Matrix J (S ⊕ N) L) (hM : LinearIndependent L M.row) :
    ∃ R : J → Row σ K N, Represents O.subtype π M R := by
  obtain ⟨p,hp⟩ := exists_optimal ν M hM
  obtain ⟨D,hD⟩ := normalize hν hp (optimal_ne_zero hν hM hp)
  exact ⟨read (D.map π),read_covers _,p,D,hD,read_matrix _⟩

variable (U : Slots σ E N) (S : Finset (σ →₀ ℕ)) (s : L)
    (g : E → MvPolynomial σ L) (B : ℕ) [Fintype (supportSet E B)]

theorem sampled (hν : Compares O.subtype ν) (hs : s ≠ 0)
    (h : ∀ j, U.recorded S (monomials s g B j)) :
    ∃ R : supportSet E B → Row σ K N,
      Represents O.subtype π (U.matrix S (monomials s g B)) R ∧
      U.Complete (U.matrix S (monomials s g B)) s g B ∧
      ∀ j, Achievable s g B (unpack (U.basis L) (U.matrix S (monomials s g B)) j) := by
  obtain ⟨R,hR⟩ := representation π ν hν _ (U.independent S s g B hs h)
  exact ⟨R,hR,U.complete S s g B h,U.achievable S s g B h⟩

end WeightedCube.NoiseFree.Slots

end

/-!
# A polynomial lift and a linear bound in the precision

This specialization of the integrated theorem uses the original
coefficient window. The price lists and their finiteness are proved
internally. The two outstanding propagation and finite-certificate
hypotheses are exactly the fields of `Problem.Checks`.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open MvPolynomial Module Weighted.Gauss Weighted.Falling Spectrum

variable {Ω L Γ k α ι β F : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype β] [LinearOrder Ω] [Fintype Ω]
    [Field F] [Algebra F L] {P : Plan Ω L Γ k α ι}
    (T : P.ListOfTests β) (U : P.Assignment)
    {d s : ℕ} {C₀ j : ℕ → ℕ} (hj : Monotone j)

def scoreBound (P : Plan Ω L Γ k α ι) (N : ℕ) :=
  ∑ i, (N * P.productLength i + 1)

omit [Fintype Ω] in
theorem capacity_le (P : Plan Ω L Γ k α ι) (F : Type) [Field F] [Algebra F L] (t : L) (N : ℕ) :
    capacityBound (series F t N) P ≤ P.scoreBound N :=
  Finset.sum_le_sum fun _ _ => series_bound F t N _

end WeightedCube.Carrier.Plan

end

/-!
# The actual minor tests on polynomial coefficients

A minor chooses one pair of coefficient exponents for each row. Matching
all these values is a finite condition. It suffices to use the union of
the active pairs on the two charts, because a pair outside the union
gives a zero column on both.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift Carrier
open scoped Classical

variable {σ E J N L L' Γ : Type} [Field L] [Field L']
    [Fintype J] [DecidableEq J]
    (ν : L → Γ) (ν' : L' → Γ)
    (p : J → MvPolynomial E (MvPolynomial σ L))
    (p' : J → MvPolynomial E (MvPolynomial σ L'))

def minor (q : J → Pair σ E) : Matrix J J L :=
  Matrix.of fun i j => coeff (q j).2 (coeff (q j).1 (p i))

omit [Fintype J] [DecidableEq J] in
theorem minor_by_address (U : Slots σ E N) (S : Finset (σ →₀ ℕ)) (q : J → S ⊕ N) :
    minor p (U.address S ∘ q) = cols (U.matrix S p) q := by
  ext i j
  exact U.entry S (q j) (p i)

def Matched : Prop :=
  ∀ q : J → Pair σ E, ν (minor p q).det = ν' (minor p' q).det

theorem Matched.encoded (h : Matched ν ν' p p') (U : Slots σ E N)
    (S : Finset (σ →₀ ℕ)) (q : J → S ⊕ N) :
    ν (cols (U.matrix S p) q).det = ν' (cols (U.matrix S p') q).det := by
  rw [← minor_by_address,← minor_by_address]
  exact h _

end WeightedCube.NoiseFree.Slots

end

/-!
# Literal subtable inclusions and projected noisy tests

Extending a box exponent by zero gives an injective map on the full
observation tuples, including the raw rows. Every fixed priority order
on ambient row labels induces orders compatible with all inclusions.
The same inclusion pulls back the noisy Gauss value at any common chart.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω L Γ I : Type} [DecidableEq Ω] [Field L] [LinearOrderedCommGroupWithZero Γ]
    (A T R : Finset Ω) (n : ℕ)

def ambientRow : Rows A n ⊕ A → (Ω →₀ ℕ) ⊕ Ω :=
  Sum.map (exponent A n) Subtype.val

omit [DecidableEq Ω] in
theorem exponent_inside (i : Rows A n) (j : A) :
    exponent A n i j.val = (i j).val := by
  unfold exponent
  rw [Finsupp.mapDomain_apply Subtype.val_injective]
  simp [Positions.box]

omit [DecidableEq Ω] in
theorem ambientRow_injective : Function.Injective (ambientRow A n) := by
  apply Function.Injective.sumMap _ Subtype.val_injective
  intro i j e
  funext a
  exact Fin.ext ((exponent_inside A n i a).symm.trans
    ((congrArg (fun d : Ω →₀ ℕ => d a.val) e).trans (exponent_inside A n j a)))

def pad (i : Rows A n) (j : T) : Fin (n+1) :=
  if h : j.val ∈ A then i ⟨j.val,h⟩ else 0

def inclusion (h : A ⊆ T) : Rows A n ⊕ A → Rows T n ⊕ T :=
  Sum.map (pad A T n) (fun i => ⟨i.val,h i.property⟩)

theorem exponent_pad (h : A ⊆ T) (i : Rows A n) :
    exponent T n (pad A T n i) = exponent A n i := by
  ext j
  by_cases ht : j ∈ T
  · rw [exponent_inside T n _ ⟨j,ht⟩]
    by_cases ha : j ∈ A
    · rw [exponent_inside A n _ ⟨j,ha⟩]
      simp [pad,ha]
    · rw [exponent_support _ _ _ _ ha]
      simp [pad,ha]
  · rw [exponent_support _ _ _ _ ht,exponent_support _ _ _ _ (fun hi => ht (h hi))]

theorem ambient_inclusion (h : A ⊆ T) (i : Rows A n ⊕ A) :
    ambientRow T n (inclusion A T n h i) = ambientRow A n i := by
  cases i with
  | inl a => exact congrArg Sum.inl (exponent_pad A T n h a)
  | inr j => rfl

theorem inclusion_injective (h : A ⊆ T) : Function.Injective (inclusion A T n h) := by
  intro i j he
  apply ambientRow_injective A n
  rw [← ambient_inclusion A T n h,← ambient_inclusion A T n h j,he]

variable [LinearOrder I] (key : (Ω →₀ ℕ) ⊕ Ω → I) (hkey : Function.Injective key)

def rowOrder := LinearOrder.lift' (key ∘ ambientRow A n) (hkey.comp (ambientRow_injective A n))

theorem inclusion_strict (h : A ⊆ T) :
    letI := rowOrder A n key hkey
    letI := rowOrder T n key hkey
    StrictMono (inclusion A T n h) := by
  intro i j hij
  change key (ambientRow T n (inclusion A T n h i)) < key (ambientRow T n (inclusion A T n h j))
  rw [ambient_inclusion,ambient_inclusion]
  exact hij

variable (b : Ω → L) (p : MvPolynomial Ω L)

theorem samples_project (h : A ⊆ T) :
    samples T R n b p ∘ inclusion A T n h = samples A R n b p := by
  funext i
  cases i with
  | inl i =>
    change coeff (exponent T n (pad A T n i)) (joint (active T) (active R) b p) =
      coeff (exponent A n i) (joint (active A) (active R) b p)
    rw [exponent_pad A T n h]
    exact (same_row A T n h _ _ i).symm
  | inr j => rfl

theorem projected_norm (u : Valuation L Γ) (h : A ⊆ T) (s : L)
    (f : MvPolynomial (Rows A n ⊕ A) L) :
    norm u (aeval (noisy (samples T R n b p) s) (rename (inclusion A T n h) f)) =
      norm u (aeval (noisy (samples A R n b p) s) f) := by
  rw [project_norm_eq _ _ _ _ (inclusion_injective A T n h),samples_project]

end WeightedCube.Carrier

end

/-!
# Simultaneous normalization on three charts

The three fields, their residue fields and the generators may differ.
The matrices are sampled monomial evaluations with the same active
column set. The only inter-chart assumptions are the values of the
actual polynomial coefficient minors.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift Carrier
open scoped Classical
attribute [local instance] Carrier.testFinite

variable {σ E L L' L₂ F F' F₂ Γ : Type}
    [Field L] [Field L'] [Field L₂] [Field F] [Field F'] [Field F₂] [LinearOrder Γ]
    [Fintype E] {O : Subring L} {O' : Subring L'} {O₂ : Subring L₂}
    (π : O →+* F) (π' : O' →+* F') (π₂ : O₂ →+* F₂)
    (ν : L → Γ) (ν' : L' → Γ) (ν₂ : L₂ → Γ)
    (s : L) (s' : L') (s₂ : L₂)
    (g : E → MvPolynomial σ L) (g' : E → MvPolynomial σ L') (g₂ : E → MvPolynomial σ L₂) (B : ℕ)

structure Simultaneous where
  A : Finset (Pair σ E)
  R : supportSet E B → Row σ F (nonconstant A)
  R' : supportSet E B → Row σ F' (nonconstant A)
  R₂ : supportSet E B → Row σ F₂ (nonconstant A)
  hm : Represents O.subtype π ((fromPairs A).matrix (constants A) (monomials s g B)) R
  hm' : Represents O'.subtype π' ((fromPairs A).matrix (constants A) (monomials s' g' B)) R'
  hm₂ : Represents O₂.subtype π₂ ((fromPairs A).matrix (constants A) (monomials s₂ g₂ B)) R₂
  hc : (fromPairs A).Complete ((fromPairs A).matrix (constants A) (monomials s g B)) s g B
  hc₂ : (fromPairs A).Complete ((fromPairs A).matrix (constants A) (monomials s₂ g₂ B)) s₂ g₂ B
  ha : ∀ j, Achievable s g B (unpack ((fromPairs A).basis L)
    ((fromPairs A).matrix (constants A) (monomials s g B)) j)
  hrow : ∀ j, Achievable s' g' B (unpack (mapped O'.subtype ((fromPairs A).basis O'))
    ((fromPairs A).matrix (constants A) (monomials s' g' B)) j)
  hvals : ∀ q : supportSet E B → ↥(constants A) ⊕ ↥(nonconstant A),
    ν (cols ((fromPairs A).matrix (constants A) (monomials s g B)) q).det =
    ν' (cols ((fromPairs A).matrix (constants A) (monomials s' g' B)) q).det
  hmvals : ∀ q : supportSet E B → ↥(constants A) ⊕ ↥(nonconstant A),
    ν (cols ((fromPairs A).matrix (constants A) (monomials s g B)) q).det =
    ν₂ (cols ((fromPairs A).matrix (constants A) (monomials s₂ g₂ B)) q).det

theorem simultaneous (hν : Compares O.subtype ν) (hν' : Compares O'.subtype ν')
    (hν₂ : Compares O₂.subtype ν₂) (hs : s ≠ 0) (hs' : s' ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₁ : Matched ν ν' (monomials s g B) (monomials s' g' B))
    (h₂ : Matched ν ν₂ (monomials s g B) (monomials s₂ g₂ B)) :
    Nonempty (Simultaneous π π' π₂ ν ν' ν₂ s s' s₂ g g' g₂ B) := by
  let A := active (monomials s g B) ∪ active (monomials s' g' B) ∪ active (monomials s₂ g₂ B)
  have a₀ : active (monomials s g B) ⊆ A :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have a₁ : active (monomials s' g' B) ⊆ A :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have a₂ : active (monomials s₂ g₂ B) ⊆ A := Finset.subset_union_right
  obtain ⟨R,hm,hc,ha⟩ := (fromPairs A).sampled π ν _ s g B hν hs (active_recorded _ a₀)
  obtain ⟨R',hm',_,hr⟩ := (fromPairs A).sampled π' ν' _ s' g' B hν' hs' (active_recorded _ a₁)
  obtain ⟨R₂,hm₂,hc₂,_⟩ := (fromPairs A).sampled π₂ ν₂ _ s₂ g₂ B hν₂ hs₂ (active_recorded _ a₂)
  refine ⟨⟨A,R,R',R₂,hm,hm',hm₂,hc,hc₂,ha,?_,
    Matched.encoded _ _ _ _ h₁ _ _,Matched.encoded _ _ _ _ h₂ _ _⟩⟩
  rw [mapped_basis]
  exact hr

end WeightedCube.NoiseFree.Slots

end

/-!
# Terminal references agree on projected observations

For A contained in T, compare both references to the union of their
free sets. At a terminal state this union preserves all scalar tests of
both tuples. Projection then supplies the companion window match required
for nonpivot inheritance at every admitted precision.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open MvPolynomial Module Weighted.Gauss
open scoped Classical

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]
    (P : Plan Ω L Γ k α ι) (x : State Ω L α) (i j : α)

abbrev Labels (i : α) := Rows (P.a i).A P.n ⊕ (P.a i).A

def reference (i : α) := samples (P.a i).A (x.refs i) P.n x.center P.p

def project (h : (P.a i).A ⊆ (P.a j).A) : P.Labels i → P.Labels j :=
  inclusion (P.a i).A (P.a j).A P.n h

variable (hx : P.Legal x) (h : P.Terminal x) (hc : ∀ i, (P.a i).count ≤ P.width)

include hx h hc in
theorem terminal_common (hin : (P.a i).A ⊆ (P.a j).A) (t : L) (ht : P.u P.s ≤ P.u t)
    (f : MvPolynomial (P.Labels i) L) :
    norm P.u (aeval (noisy (P.reference x i) t) f) =
    norm P.u (aeval (noisy (P.reference x j ∘ P.project i j hin) t) f) := by
  have h₁ := P.terminal_union x h i (x.refs j) ((hx.size j).trans (hc j)) t ht f
  have h₂ := P.terminal_union x h j (x.refs i) ((hx.size i).trans (hc i)) t ht
    (rename (inclusion _ _ P.n hin) f)
  unfold Observer.scalar at h₁ h₂
  rw [projected_norm,projected_norm,Finset.union_comm] at h₂
  rw [reference,reference,project,samples_project]
  exact h₁.trans h₂.symm

end WeightedCube.Carrier.Plan

end
