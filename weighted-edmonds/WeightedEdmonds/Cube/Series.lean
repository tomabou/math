import WeightedEdmonds.Cube.Budget

/-!
# From the ambient polynomial to the coefficient tuples

At a center over the constants, extracting an observation tuple is
linear in the polynomial coefficients apart from the raw coordinates.
It therefore preserves a common coefficient space containing the constants.
The same argument in the valuation ring preserves approximations modulo
the noise scale.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Spectrum

open MvPolynomial Weighted.Gauss Table
open scoped Classical

variable {Ω F L Γ : Type} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] [DecidableEq Ω]
    (A R : Finset Ω) (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L)

theorem joint_in_ring (O : Subring L) (hb : ∀ i, b i ∈ O) (hp : ∀ d, coeff d p ∈ O)
    (d e : Ω →₀ ℕ) :
    coeff e (coeff d (joint (active A) (active R) b p)) ∈ O := by
  have hm : p ∈ Set.range (MvPolynomial.map (σ := Ω) O.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_,hp a⟩,rfl⟩
  obtain ⟨z,rfl⟩ := hm
  let c : Ω → O := fun i => ⟨b i,hb i⟩
  have he := map_nested O.subtype (active A) (active R) c z
  change MvPolynomial.map _ _ = joint _ _ b _ at he
  rw [← he,coeff_map,coeff_map]
  exact (coeff e (coeff d (joint (active A) (active R) c z))).property

theorem joint_C (x : L) : joint (active A) (active R) b (C x) = C (C x) := by
  simp [Table.joint,localize]

namespace Levels

variable (V : Levels F L)

def constants : Subring L where
  carrier := V.space 0
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  neg_mem' := Submodule.neg_mem _
  one_mem' := V.one
  mul_mem' := V.mul

theorem joint_space (hb : ∀ i, b i ∈ V.space 0) (hp : V.Contains 1 p) (d : Ω →₀ ℕ) :
    V.Contains 1 (coeff d (joint (active A) (active R) b p)) := by
  conv_rhs => rw [p.as_sum,map_sum,coeff_sum]
  apply V.sum
  intro a _
  let m : MvPolynomial Ω L := monomial a 1
  have hm : ∀ e, coeff e m ∈ V.constants := by
    intro e
    rw [show m = monomial a 1 from rfl,coeff_monomial]
    split <;> simp
  have h₀ : V.Contains 0 (coeff d (joint (active A) (active R) b m)) :=
    fun e => joint_in_ring A R b m V.constants hb hm d e
  have he : monomial a (coeff a p) = C (coeff a p) * m := by simp [m,C_mul_monomial]
  rw [he,map_mul,joint_C,coeff_C_mul]
  exact (V.constant (hp a)).mul h₀

theorem sample_space (hb : ∀ i, b i ∈ V.space 0) (hp : V.Contains 1 p)
    (i : Rows A n ⊕ A) : V.Contains 1 (samples A R n b p i) := by
  cases i with
  | inl j => exact V.joint_space A R b p hb hp _
  | inr j =>
    change V.Contains 1 (point (active R) b j.val)
    rw [active_point]
    refine ((V.constant (hb _)).add ?_).mono (Nat.zero_le _)
    split
    · exact V.atom _
    · exact V.zero

end Levels

variable (u : Valuation L Γ)

theorem joint_small {s : L} (hs : s ≠ 0) (hb : ∀ i, b i ∈ u.integer)
    (hp : norm u p ≤ u s) (d : Ω →₀ ℕ) :
    norm u (coeff d (joint (active A) (active R) b p)) ≤ u s := by
  rw [norm_scale_iff u hs] at hp ⊢
  have h := joint_in_ring A R b (C s⁻¹ * p) u.integer hb ((norm_le_iff u).mp hp) d
  simp only [map_mul,joint_C,coeff_C_mul] at h
  apply (norm_le_iff u).mpr
  intro e
  rw [coeff_C_mul]
  exact h e

theorem samples_lift (p' : MvPolynomial Ω L) {s : L} (hs : s ≠ 0) (hb : ∀ i, b i ∈ u.integer)
    (hp : norm u (p' - p) ≤ u s) (i : Rows A n ⊕ A) :
    norm u (samples A R n b p' i - samples A R n b p i) ≤ u s := by
  cases i with
  | inl j =>
    have h := joint_small A R b (p'-p) u hs hb hp (exponent A n j)
    rw [map_sub,coeff_sub] at h
    exact h
  | inr j =>
    change norm u (point (active R) b j.val - point (active R) b j.val) ≤ _
    rw [sub_self,norm_zero]
    exact zero_le'

end WeightedCube.Carrier.Spectrum

end

/-!
# Constructing the finite price lists

Assume that one lift of the ambient polynomial has all its coefficients
in a finite-dimensional space over a trivially valued subfield. The
observation scores then admit explicit cardinality bounds even if the
possible values have arbitrarily small gaps. The lists serve only to
bound the number of improvements. The search does not enumerate them.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open MvPolynomial Module Weighted.Gauss Table Spectrum
open scoped Classical

variable {Ω L Γ k α ι F : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [DecidableEq Ω] [Field F] [Algebra F L]
    (P : Plan Ω L Γ k α ι) (V : Levels F L)

def productLength (i : α) := Fintype.card (P.a i).J * (P.a i).B

structure Profile : Prop where
  constants : ∀ a : F, a ≠ 0 → P.u (algebraMap F L a) = 1
  centers : ∀ b, P.allowed b → ∀ i, b i ∈ V.space 0 ∧ b i ∈ P.u.integer
  tests : ∀ i j, V.Contains 0 ((P.a i).v j).val
  scale : P.s ∈ V.space 1
  representative : ∃ p' : MvPolynomial Ω L,
    V.Contains 1 p' ∧ norm P.u (p' - P.p) ≤ P.u P.s

theorem price_witness (h : P.Profile V) (x : State Ω L α) (hx : P.Legal x) (i : α) :
    ∃ z ∈ V.space (P.productLength i), z ≠ 0 ∧ P.price x i = P.u z := by
  obtain ⟨q,hq,hp⟩ := h.representative
  have h₀ := h.centers _ hx.allowed
  let A := (P.a i).A
  let Y := samples A (x.refs i) P.n x.center P.p
  let Z := samples A (x.refs i) P.n x.center q
  have hz : ∀ j, V.Contains 1 (Z j) :=
    V.sample_space A (x.refs i) P.n x.center q (fun t => (h₀ t).1) hq
  have he : ∀ j, norm P.u (Z j - Y j) ≤ P.u P.s :=
    samples_lift A (x.refs i) P.n x.center P.p P.u q P.hs (fun t => (h₀ t).2) hp
  exact V.score_lift P.u (P.a i).v Y Z P.hs h.scale (h.tests i) hz he

theorem finite_prices (h : P.Profile V) :
    ∃ H : P.Prices, H.capacity ≤ ∑ i, finrank F (V.space (P.productLength i)) := by
  have hV (d : ℕ) : Module.Finite F (V.space d) := V.finite d
  letI := hV
  choose S hs ht using fun i => value_set P.u h.constants (V.space (P.productLength i))
  have hcover (x : State Ω L α) (hx : P.Legal x) (i : α) : P.price x i ∈ S i := by
    obtain ⟨z,hz,hn,he⟩ := P.price_witness V h x hx i
    rw [he]
    exact ht i z hz hn
  exact ⟨⟨S,hcover⟩,Finset.sum_le_sum (fun j _ => hs j)⟩

end WeightedCube.Carrier.Plan

end

/-!
# The sharper bound for consecutive exponents

For a lift in the span of 1,t,...,t^P every level-d product belongs
to the span of the powers through t^(Pd). Thus the number of possible
scores is bounded linearly in P times the fixed row and degree factors.
Neither linear independence of these powers nor discreteness of the
ambient value group is needed.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Spectrum

open Module
open scoped Classical

variable (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] (t : L) (P d : ℕ)

def powers (i : Fin (P+1)) : L := t ^ i.val

theorem powers_one : ∃ i, powers t P i = 1 := ⟨0,by simp [powers]⟩

def series := generated F (powers t P) (powers_one t P)

theorem series_span :
    (series F t P).space d ≤ Submodule.span F (Set.range (powers t (P*d))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  have he : ∑ i, (w i).val ≤ P*d := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => Nat.le_of_lt_succ (w i).isLt)
    simpa [mul_comm] using h
  apply Submodule.subset_span
  refine ⟨⟨_,Nat.lt_succ_of_le he⟩,?_⟩
  rw [word,powers]
  simp only [powers,Finset.prod_pow_eq_pow_sum]

theorem series_bound : finrank F ((series F t P).space d) ≤ P*d+1 := by
  let V := Submodule.span F (Set.range (powers t (P*d)))
  haveI : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range _)
  have h : finrank F V ≤ P*d+1 := by
    simpa only [V,Set.finrank,Fintype.card_fin] using
      (finrank_range_le_card (R := F) (powers t (P*d)))
  exact (Submodule.finrank_mono (series_span F t P d)).trans h

end WeightedCube.Carrier.Spectrum

namespace WeightedCube.Carrier.Plan

end WeightedCube.Carrier.Plan

end
