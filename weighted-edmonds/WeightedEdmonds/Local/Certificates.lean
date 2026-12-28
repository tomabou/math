import Mathlib.Algebra.MvPolynomial.Funext
import WeightedEdmonds.Local.Blocks

/-!
# Moving an external displacement through the coefficient rings

The generic lower bound naturally lives in K[z][U][t], while reconstruction
uses K[U][z][t]. The swap is a homomorphism that preserves the t index.
-/

noncomputable section

namespace WSlope.Global

open Polynomial

variable {P d : Nat} {σ K ι : Type} [CommRing K]

def lineSlice (slice : Slice P σ K) (H : Table P d (σ → K)) :
    Slice P σ (Polynomial K) :=
  evalLine (mapSlice C slice) (mapTable C H) X

def transposeCoeff : Test σ (Polynomial K) →+* Curve σ K :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun x => C (MvPolynomial.X x))

def transposePlane : Curve σ (Polynomial K) →+* Plane σ K :=
  Polynomial.mapRingHom transposeCoeff

@[simp] theorem transposePlane_X : transposePlane (X : Curve σ (Polynomial K)) = X :=
  Polynomial.map_X _

@[simp] theorem transposePlane_noise (x : σ) :
    transposePlane (C (MvPolynomial.X x) : Curve σ (Polynomial K)) = noise x := by
  simp [transposePlane, transposeCoeff, noise]

@[simp] theorem transposePlane_ground (p : Polynomial K) :
    transposePlane (C (MvPolynomial.C p) : Curve σ (Polynomial K)) =
      C (p.map MvPolynomial.C) := by
  simp [transposePlane, transposeCoeff]

theorem transpose_input (slice : Slice P σ K) (H : Table P d (σ → K)) (x : σ) :
    transposePlane (centerInput (lineSlice slice H) x) =
      body X externalVar slice H x + X ^ P * noise x := by
  simp only [centerInput, map_add, map_mul, map_pow, map_sum,
    transposePlane_X, transposePlane_noise, transposePlane_ground]
  congr 1
  unfold lineSlice evalLine mapSlice mapTable body
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, map_add, map_sum, map_mul, map_pow,
    add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp only [scalar, RingHom.comp_apply, externalVar, ord, deg]
  ring

theorem transpose_center (slice : Slice P σ K) (H : Table P d (σ → K)) (f : Test σ K) :
    transposePlane (atCenter (lineSlice slice H) (MvPolynomial.map C f)) =
      exactTable slice H (fun _ => 0) f := by
  unfold atCenter exactTable
  induction f using MvPolynomial.induction_on with
  | C r => simp [scalar]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, map_add]
  | mul_X f x hf =>
      rw [map_mul, map_mul, map_mul, hf, map_mul, MvPolynomial.map_X,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', transpose_input,
        map_zero, mul_zero, add_zero]

theorem flip_lower (slice : Slice P σ K) (H : Table P d (σ → K))
    (tests : ι → Test σ K) (ord : ι → Nat)
    (hl : LowerAt (lineSlice slice H) (mapTests C tests) ord) :
    RawLower slice H (fun _ => 0) tests ord := by
  intro a k hk
  rw [← transpose_center]
  change ((atCenter (lineSlice slice H) (mapTests C tests a)).map transposeCoeff).coeff k = 0
  rw [Polynomial.coeff_map, hl a k hk, map_zero]

end WSlope.Global

end

/-!
# A polynomial and numerical certificate for one sparse oracle

Each block uses one group order vector. All coefficients below it vanish
at a formal displacement. The orders are attained and the linear responses
separate missing directions at the one stored numerical point. These
conditions imply every line and path hypothesis required by the solver.
-/

noncomputable section

namespace WSlope.Global

open Polynomial

variable {P s d : Nat} {μ σ ι K : Type}

theorem no_tail [CommRing K] (slice : Slice P σ K) (H : Table P d (σ → K))
    (f : Test σ K) :
    exactTable slice H (fun _ => 0) f = atTable X externalVar slice H f := by
  simp [exactTable, atTable]

theorem no_tail_reduced [CommRing K] (slice : Slice P σ K) (H : Table P d (σ → K))
    (tests : ι → Test σ K) (ord : ι → Nat) :
    exactReduced slice H (fun _ => 0) tests ord = knownReduced slice tests ord := by
  funext a
  rw [exactReduced, knownReduced, no_tail, ← center_table slice H]
  change _ = ((atTable X externalVar slice H (tests a)).map constantCoeff).coeff (ord a)
  rw [Polynomial.coeff_map]
  rfl

variable [Field K] [Fintype μ] [DecidableEq μ]

theorem lower_at_origin (A : Full P d μ K)
    (e : Block s μ) (tests : ι → Test (Local s d) K) (ord : ι → Nat)
    (h : UniversalLower A e tests ord) (j : μ) (hj : j ∉ Set.range e) :
    RawLower (centerPart e (observe s A)) (positivePart j e A) (fun _ => 0) tests ord := by
  have hm : mapFull (RingHom.id K) A = A := rfl
  have ht : mapTests (RingHom.id K) tests = tests := by
    funext a
    apply MvPolynomial.ext
    intro m
    simp only [mapTests, MvPolynomial.coeff_map, RingHom.id_apply]
  have hl := lower_at_external (RingHom.id K) 0 A e tests ord h j hj
  dsimp only at hl
  rw [hm, ht, moved_zero] at hl
  exact flip_lower _ _ _ _ hl

structure CertifiedAt (sys : System s d ι K) (A : Full P d μ K)
    (e : Block s μ) (ord : ι → Nat) : Prop where
  lower : UniversalLower A e sys.tests ord
  common : ∀ a b, b ∈ sys.peers a → ord b = ord a
  attained : ∀ a, ∃ b ∈ sys.peers a,
    knownReduced (centerPart e (observe s A)) sys.tests ord b ≠ 0
  good : Good (Known s d) (knownReduced (centerPart e (observe s A)) sys.tests ord)

/-- The search cutoff follows from the test degrees and the precision. -/
def Certified (sys : System s d ι K) (A : Full P d μ K) : Prop :=
  (∃ B : Nat, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B) ∧
  ∀ e, ∃ ord, CertifiedAt sys A e ord

theorem Certified.ready {sys : System s d ι K} {A : Full P d μ K}
    (h : Certified sys A) : Ready sys A := by
  obtain ⟨⟨B,hB,hdeg⟩,he⟩ := h
  intro j e hj
  obtain ⟨ord,ho⟩ := he e
  have hl := lower_at_origin A e sys.tests ord ho.lower j hj
  have hr := no_tail_reduced (centerPart e (observe s A)) (positivePart j e A) sys.tests ord
  have ha : ∀ a, ∃ b ∈ sys.peers a,
      exactReduced (centerPart e (observe s A)) (positivePart j e A)
        (fun _ => 0) sys.tests ord b ≠ 0 := by
    rw [hr]
    exact ho.attained
  have hb : ∀ a, ord a ≤ B * P := by
    intro a
    obtain ⟨b,hb,hn⟩ := ha a
    have hf : sys.tests b ≠ 0 := by
      intro hz
      apply hn
      simp [exactReduced, exactTable, hz]
    rw [← ho.common a b hb]
    exact exact_order_bound _ _ _ _ _ B hf (hdeg b) (hl b)
  refine ⟨ord, ⟨fun _ => 0, ⟨hl, fun a => (hb a).trans hB, ho.common, ha⟩, ?_⟩, ?_⟩
  · rw [hr]
    exact ho.good
  · intro r _
    exact ⟨fun _ => 0, flip_lower _ _ _ _
      (lower_at_external C r A e sys.tests ord ho.lower j hj)⟩

end WSlope.Global

end

/-!
# Nonempty open conditions for a numerical center

A single chart admitting the desired minor over an extension field
gives a nonzero polynomial on base-field displacements. The same
construction treats nonzero coefficients needed for order attainment.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {K L μ σ ι : Type} [Field K] [Field L]

/-- The condition holds whenever a nonzero witness polynomial is nonzero. -/
def HoldsOpen (p : (μ → K) → Prop) : Prop :=
  ∃ f : MvPolynomial μ K, f ≠ 0 ∧ ∀ r, MvPolynomial.eval r f ≠ 0 → p r

theorem HoldsOpen.mono {p q : (μ → K) → Prop} (h : HoldsOpen p)
    (imp : ∀ r, p r → q r) : HoldsOpen q := by
  obtain ⟨f,hf,hp⟩ := h
  exact ⟨f,hf,fun r hr => imp r (hp r hr)⟩

theorem HoldsOpen.and {p q : (μ → K) → Prop} (h : HoldsOpen p) (h' : HoldsOpen q) :
    HoldsOpen (fun r => p r ∧ q r) := by
  obtain ⟨f,hf,hp⟩ := h
  obtain ⟨g,hg,hq⟩ := h'
  refine ⟨f*g,mul_ne_zero hf hg,?_⟩
  intro r hr
  rw [map_mul] at hr
  exact ⟨hp r (left_ne_zero_of_mul hr),hq r (right_ne_zero_of_mul hr)⟩

theorem holdsOpen_all {α : Type} [Finite α] {p : α → (μ → K) → Prop}
    (h : ∀ i, HoldsOpen (p i)) : HoldsOpen (fun r => ∀ i, p i r) := by
  classical
  letI := Fintype.ofFinite α
  unfold HoldsOpen at h
  choose f hf hp using h
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.mpr (fun i _ => hf i), ?_⟩
  intro r hr i
  rw [map_prod] at hr
  exact hp i r (Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ i))

theorem HoldsOpen.exists_point [Infinite K] {p : (μ → K) → Prop}
    (h : HoldsOpen p) : ∃ r, p r := by
  obtain ⟨f,hf,hp⟩ := h
  by_contra! hn
  apply hf
  apply MvPolynomial.funext
  intro r
  rw [map_zero]
  by_contra he
  exact hn r (hp r he)

theorem holdsOpen_nonzero (g : Test σ (MvPolynomial μ K))
    (φ : MvPolynomial μ K →+* L) (h : MvPolynomial.map φ g ≠ 0) :
    HoldsOpen (fun r => MvPolynomial.map (MvPolynomial.eval r) g ≠ 0) := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr h
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_map] at hn
  refine ⟨coeff m g, fun hz => hn (by rw [hz,map_zero]), ?_⟩
  intro r hr hz
  apply hr
  rw [← MvPolynomial.coeff_map, hz, coeff_zero]

theorem holdsOpen_good [Fintype σ] [DecidableEq σ] (known : σ → Prop) [DecidablePred known]
    (g : ι → Test σ (MvPolynomial μ K)) (φ : MvPolynomial μ K →+* L)
    (h : Good known (mapTests φ g)) :
    HoldsOpen (fun r => Good known (mapTests (MvPolynomial.eval r) g)) := by
  obtain ⟨row,expo,hu⟩ := exists_minor known (mapTests φ g) h
  have hn := hu.ne_zero
  rw [← map_systemMatrix, ← RingHom.map_det] at hn
  refine ⟨(systemMatrix known row expo g).det, fun hz => hn (by rw [hz,map_zero]), ?_⟩
  intro r hr
  rw [RingHom.map_det, map_systemMatrix] at hr
  exact matrix_good known row expo _ (isUnit_iff_ne_zero.mpr hr)

end WSlope.Global

end

/-!
# One shared numerical point from independent block witnesses

The test matrices and lead coefficients are polynomial in the full shift.
A witness of the desired properties for each block can be taken over an
extension, and may use a completely different displacement in each block.
Taking the intersection gives a common numerical center over an infinite
base field.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {P s d : Nat} {μ K L ι : Type} [Field K] [Field L] [Fintype μ] [DecidableEq μ]

theorem UniversalLower.moved {A : Full P d μ K} {e : Block s μ}
    {tests : ι → Test (Local s d) K} {ord : ι → Nat}
    (h : UniversalLower A e tests ord) (c : μ → K) :
    UniversalLower (Global.moved A c) e tests ord := by
  unfold UniversalLower genericTable
  rw [map_moved, moved_compose]
  exact lower_at_shift C _ A e tests ord h

def lead (A : Full P d μ K) (e : Block s μ) (tests : ι → Test (Local s d) K)
    (ord : ι → Nat) : ι → Test (Local s d) (MvPolynomial μ K) :=
  knownReduced (centerPart e (observe s (genericTable A))) (mapTests C tests) ord

theorem lead_at (A : Full P d μ K) (e : Block s μ) (tests : ι → Test (Local s d) K)
    (ord : ι → Nat) (φ : K →+* L) (r : μ → L) :
    mapTests (MvPolynomial.eval₂Hom φ r) (lead A e tests ord) =
      knownReduced (centerPart e (observe s (moved (mapFull φ A) r))) (mapTests φ tests) ord := by
  have he : (MvPolynomial.eval₂Hom φ r).comp C = φ :=
    RingHom.ext fun a => MvPolynomial.eval₂Hom_C φ r a
  rw [lead, map_knownReduced, map_centerPart, map_observe, genericTable_at,
    map_tests_comp, he]

theorem lead_eval (A : Full P d μ K) (e : Block s μ) (tests : ι → Test (Local s d) K)
    (ord : ι → Nat) (r : μ → K) :
    mapTests (MvPolynomial.eval r) (lead A e tests ord) =
      knownReduced (centerPart e (observe s (moved A r))) tests ord := by
  have ht : mapTests (RingHom.id K) tests = tests := by
    funext a
    apply MvPolynomial.ext
    intro m
    simp only [mapTests, MvPolynomial.coeff_map, RingHom.id_apply]
  have hl := lead_at A e tests ord (RingHom.id K) r
  rw [ht] at hl
  exact hl

structure Witness (sys : System s d ι K) (A : Full P d μ K)
    (e : Block s μ) (ord : ι → Nat) (φ : K →+* L) (r : μ → L) : Prop where
  lower : UniversalLower A e sys.tests ord
  common : ∀ a b, b ∈ sys.peers a → ord b = ord a
  attained : ∀ a, ∃ b ∈ sys.peers a,
    knownReduced (centerPart e (observe s (moved (mapFull φ A) r))) (mapTests φ sys.tests) ord b ≠ 0
  good : Good (Known s d) (knownReduced (centerPart e (observe s (moved (mapFull φ A) r)))
    (mapTests φ sys.tests) ord)

theorem Witness.holdsOpen [Finite ι] {sys : System s d ι K} {A : Full P d μ K}
    {e : Block s μ} {ord : ι → Nat} {φ : K →+* L} {r : μ → L}
    (h : Witness sys A e ord φ r) :
    HoldsOpen (fun c => CertifiedAt sys (moved A c) e ord) := by
  let g := lead A e sys.tests ord
  have hg := h.good
  rw [← lead_at] at hg
  have ho := holdsOpen_good (Known s d) g (MvPolynomial.eval₂Hom φ r) hg
  have ha : ∀ a, HoldsOpen (fun c => ∃ b ∈ sys.peers a,
      mapTests (MvPolynomial.eval c) g b ≠ 0) := by
    intro a
    obtain ⟨b,hb,hn⟩ := h.attained a
    rw [← lead_at] at hn
    exact (holdsOpen_nonzero (g b) (MvPolynomial.eval₂Hom φ r) hn).mono
      (fun _ hz => ⟨b,hb,hz⟩)
  apply (ho.and (holdsOpen_all ha)).mono
  intro c hc
  refine ⟨h.lower.moved c, h.common, ?_, ?_⟩
  · rw [← lead_eval]
    exact hc.2
  · rw [← lead_eval]
    exact hc.1

theorem holdsOpen_certified [Finite ι] (sys : System s d ι K) (A : Full P d μ K)
    (hb : ∃ B : Nat, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B)
    (φ : K →+* L)
    (hw : ∀ e, ∃ ord r, Witness sys A e ord φ r) :
    HoldsOpen (fun c => Certified sys (moved A c)) := by
  have h : ∀ e, HoldsOpen (fun c => ∃ ord, CertifiedAt sys (moved A c) e ord) := by
    intro e
    obtain ⟨ord,_,hh⟩ := hw e
    exact hh.holdsOpen.mono (fun _ hs => ⟨ord,hs⟩)
  exact (holdsOpen_all h).mono fun _ hs => ⟨hb,hs⟩

end WSlope.Global

end

/-!
# Internal shifts as global displacements

Extending an internal displacement by zero translates each coefficient
block by its own smaller translation matrix. The proof compares the
two coefficient boxes by injective renaming of monomials.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {P s d : Nat} {μ K : Type} [CommRing K]

def extendBlock (e : Block s μ) (r : Fin s → K) : μ → K :=
  Function.extend e r 0

@[simp] theorem extendBlock_apply (e : Block s μ) (r : Fin s → K) (i : Fin s) :
    extendBlock e r (e i) = r i :=
  e.injective.extend_apply r 0 i

theorem extendBlock_zero (e : Block s μ) (r : Fin s → K) {i : μ}
    (hi : i ∉ Set.range e) : extendBlock e r i = 0 :=
  Function.extend_apply' (f := e) r (0 : μ → K) i hi

theorem rename_shift (e : Block s μ) (r : Fin s → K) (f : MvPolynomial (Fin s) K) :
    rename e (WeightedCube.shift r f) = WeightedCube.shift (extendBlock e r) (rename e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
      rw [map_mul, map_mul, hf, map_mul, map_mul, rename_X]
      simp [WeightedCube.shift]

variable [Fintype μ] [DecidableEq μ]

theorem box_insertLocal (e : Block s μ) (u : Local s d) :
    box μ d (insertLocal e u) = Finsupp.mapDomain e (box (Fin s) d u) := by
  apply Finsupp.ext
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [Finsupp.mapDomain_apply e.injective, box_apply, insertLocal_apply, box_apply]
  · rw [Finsupp.mapDomain_notin_range _ _ hj, box_apply, insertLocal_zero e u hj]
    rfl

theorem shiftEntry_insertLocal (e : Block s μ) (r : Fin s → K) (u v : Local s d) :
    shiftEntry (box μ d) (extendBlock e r) (insertLocal e u) (insertLocal e v) =
      shiftEntry (box (Fin s) d) r u v := by
  unfold shiftEntry
  rw [box_insertLocal, box_insertLocal, ← rename_monomial, ← rename_shift,
    coeff_rename_mapDomain _ e.injective]

variable [Nontrivial K]

theorem shiftEntry_outer_zero (e : Block s μ) (r : Fin s → K) (u : Local s d)
    (v : Exponents μ d) (hv : v ∉ Set.range (insertLocal e (d := d))) :
    shiftEntry (box μ d) (extendBlock e r) (insertLocal e u) v = 0 := by
  by_contra hn
  apply hv
  refine ⟨v ∘ e,?_⟩
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [insertLocal_apply]
    rfl
  · have he := fixed_coordinate _ _ (extendBlock_zero e r hj)
      (box μ d (insertLocal e u)) (box μ d v) 1 hn
    rw [box_apply, box_apply, insertLocal_zero e u hj] at he
    rw [insertLocal_zero e _ hj]
    exact Fin.ext he

theorem translate_insertLocal (e : Block s μ) (r : Fin s → K) (v : Exponents μ d → K)
    (u : Local s d) :
    translateVec (box μ d) (extendBlock e r) v (insertLocal e u) =
      translateVec (box (Fin s) d) r (v ∘ insertLocal e) u := by
  have hi : Function.Injective (insertLocal e (d := d)) := by
    intro x y h
    funext i
    simpa only [insertLocal_apply] using congrFun h (e i)
  symm
  unfold translateVec transformVec
  apply Fintype.sum_of_injective (insertLocal e) hi
  · intro w hw
    rw [shiftEntry_outer_zero e r u w hw, zero_mul]
  · intro w
    rw [shiftEntry_insertLocal]
    rfl

def shiftSlice (r : Fin s → K) (slice : Slice P (Local s d) K) :
    Slice P (Local s d) K :=
  fun b => translateVec (box (Fin s) d) r (slice b)

theorem shiftSlice_eq (e : Block s μ) (r : Fin s → K) (A : Full P d μ K) :
    centerPart e (observe s (moved A (extendBlock e r))) =
      shiftSlice r (centerPart e (observe s A)) := by
  funext b u
  exact translate_insertLocal e r (A b) u

end WSlope.Global

end

/-!
# Exact lifts over a scalar extension

Any lift of the true truncated slice has the same lower vanishing.
An arbitrary translated lift realizes the corresponding translated
truncated slice, with no degree condition on the discarded tail.
-/

noncomputable section

namespace WSlope.Global

open Polynomial

variable {P s d : Nat} {σ μ ι K L : Type} [CommRing K] [CommRing L]

theorem put_tail (slice : Slice P σ K) (H : Table P d (σ → K)) (D : σ → Tail K)
    (f : Test σ K) :
    dropTail (fun x => -D x) (atTable X externalVar slice H f) =
      exactTable slice H D f := by
  unfold exactTable atTable
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · exact RingHom.ext (drop_scalar _)
  · funext x
    simp only [body, map_sum, map_mul, map_add, map_pow, drop_scalar,
      drop_X, drop_external, map_neg, drop_noise]
    ring

theorem lower_with_tail {slice : Slice P σ K} {H : Table P d (σ → K)}
    {tests : ι → Test σ K} {ord : ι → Nat}
    (hl : RawLower slice H (fun _ => 0) tests ord) (D : σ → Tail K) :
    RawLower slice H D tests ord := by
  intro a
  obtain ⟨g,hg⟩ := Polynomial.X_pow_dvd_iff.mpr (hl a)
  rw [no_tail] at hg
  apply Polynomial.X_pow_dvd_iff.mp
  rw [← put_tail, hg, map_mul, map_pow, drop_X]
  exact dvd_mul_right _ _

def constantTail (v : σ → Polynomial K) : σ → Tail K :=
  fun x => (v x).map C

theorem constantTail_map (v : σ → Polynomial K) (x : σ) :
    (constantTail v x).map constantCoeff = v x := by
  apply Polynomial.ext
  intro k
  simp [constantTail]

def tailSeries (D : σ → Tail K) (x : σ) : Polynomial K :=
  (D x).map constantCoeff

def truncSeries (slice : Slice P σ K) (x : σ) : Polynomial K :=
  ∑ b, C (slice b x) * X ^ b.val

theorem full_series (slice : Slice P σ K) (D : σ → Tail K) :
    fullSlice slice D = truncSeries slice + (fun x => X ^ P * tailSeries D x) := rfl

theorem trunc_map (slice : Slice P σ K) (φ : K →+* L) :
    (fun x => (truncSeries slice x).map φ) = truncSeries (mapSlice φ slice) := by
  funext x
  simp [truncSeries, mapSlice, Polynomial.map_sum]

theorem translateSum {α : Type} [Fintype α] [Fintype σ]
    (pos : σ ↪ (μ →₀ Nat)) (r : μ → K) (v : α → σ → K) :
    translateVec pos r (fun x => ∑ a, v a x) = fun x => ∑ a, translateVec pos r (v a) x := by
  funext x
  unfold translateVec transformVec
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem trunc_shift (slice : Slice P (Local s d) K) (r : Fin s → K) :
    translateVec (box (Fin s) d) (C ∘ r) (truncSeries slice) =
      truncSeries (shiftSlice r slice) := by
  have ht : truncSeries slice = fun x => ∑ b, X ^ b.val * C (slice b x) := by
    funext x
    simp only [truncSeries, mul_comm]
  rw [ht, translateSum _ _ (fun b x => X ^ b.val * C (slice b x))]
  funext x
  unfold truncSeries
  apply Finset.sum_congr rfl
  intro b _
  have hm := map_translateVec C (box (Fin s) d) r (slice b)
  rw [translateVec_scale]
  exact (mul_comm _ _).trans (congrArg (· * X ^ b.val) (congrFun hm.symm x))

theorem translated_lift (slice : Slice P (Local s d) K) (D : Local s d → Tail K)
    (φ : K →+* L) (r : Fin s → L) :
    ∃ D' : Local s d → Tail L,
      fullSlice (shiftSlice r (mapSlice φ slice)) D' =
        translateVec (box (Fin s) d) (C ∘ r) (fun x => (fullSlice slice D x).map φ) := by
  let v := fun x => (tailSeries D x).map φ
  let w := translateVec (box (Fin s) d) (C ∘ r) v
  have he : (fun x => (fullSlice slice D x).map φ) =
      truncSeries (mapSlice φ slice) + (fun x => X ^ P * v x) := by
    rw [full_series, ← trunc_map]
    funext x
    simp [v]
  refine ⟨constantTail w, ?_⟩
  rw [he, translateVec_add, trunc_shift, translateVec_scale, full_series]
  have hw : tailSeries (constantTail w) = w := funext (constantTail_map w)
  rw [hw]

end WSlope.Global

end

/-!
# From exact sparse relations to a displacement witness

One unshifted reference per block suffices. The references need not agree
between blocks. In each block the independent internal displacement is
realized by adding a vector supported in that block to the global shift.
-/

noncomputable section

namespace WSlope.Global

open Polynomial

variable {P s d : Nat} {μ K F ι β : Type} [Field K] [Field F] [Fintype μ] [DecidableEq μ]

omit [DecidableEq μ] in
theorem outside_block (hs : s < Fintype.card μ) (e : Block s μ) :
    ∃ j, j ∉ Set.range e := by
  by_contra! h
  have he := Fintype.card_le_of_surjective e h
  rw [Fintype.card_fin] at he
  exact Nat.not_le_of_lt hs he

theorem shifted_block (A : Full P d μ K) (e : Block s μ) (θ : μ → K)
    (φ : K →+* F) (r : Fin s → F) :
    centerPart e (observe s (moved (mapFull φ A) (extendBlock e r + φ ∘ θ))) =
      shiftSlice r (mapSlice φ (centerPart e (observe s (moved A θ)))) := by
  rw [map_centerPart, map_observe, map_moved, ← moved_compose, shiftSlice_eq]

theorem moved_nonzero {σ : Type} {g : Test σ F} (c : σ → F)
    (hn : g ≠ 0) : move c g ≠ 0 := by
  intro h
  have he := congrArg (move (fun x => -c x)) h
  rw [undo_move, map_zero] at he
  exact hn he

open Raw

variable [Fintype β] [Fintype ι]

structure RawReference (A : Full P d μ K) (e : Block s μ)
    (f : ι → Test (Local s d) K) (ord : ι → Nat) (ℓ : Nat)
    (θ : μ → K) (D : Local s d → Tail K) : Prop where
  sparse : SparseRelations P (fullSlice (centerPart e (observe s (moved A θ))) D) ord f ℓ
  attained : ∀ a,
    (evalSlice P (fullSlice (centerPart e (observe s (moved A θ))) D) (f a)).coeff (ord a) ≠ 0

variable [Algebra (WeightedCube.Params (Fin s) K) F]
  [IsFractionRing (WeightedCube.Params (Fin s) K) F]

theorem generic_witness (hs : s < Fintype.card μ) (A : Full P d μ K)
    (e : Block s μ) (vp : β ↪ (Fin s →₀ Nat)) (hz : ∃ b, vp b = 0)
    (f : ι → Test (Local s d) K) (sys : System s d (ι × β) K)
    (ht : Expanded (box (Fin s) d) vp f sys.tests) (hp : sys.peers = peers)
    (ord : ι → Nat) (hl : UniversalLower A e sys.tests (grouped ord))
    {ℓ : Nat} (hℓ : ℓ ≤ 2 ^ s) (θ : μ → K) (D : Local s d → Tail K)
    (href : RawReference A e f ord ℓ θ D) :
    ∃ r, Witness sys A e (grouped ord) (WeightedCube.baseMap (Fin s) K F) r := by
  let φ := WeightedCube.baseMap (Fin s) K F
  let u := WeightedCube.generic (Fin s) K F
  let r := extendBlock e u + φ ∘ θ
  let B := moved (mapFull φ A) r
  let slice := centerPart e (observe s (moved A θ))
  let slice' := centerPart e (observe s B)
  have he : slice' = shiftSlice u (mapSlice φ slice) := shifted_block A e θ φ u
  obtain ⟨D',hD'⟩ := translated_lift slice D φ u
  rw [← he] at hD'
  obtain ⟨j,hj⟩ := outside_block hs e
  have hraw : RawLower slice' (positivePart j e B) D'
      (mapTests φ sys.tests) (grouped ord) := by
    apply lower_with_tail
    exact flip_lower _ _ _ _ (lower_at_external φ r A e sys.tests _ hl j hj)
  have hmax : ∀ a, ord a ≤ Finset.univ.sup ord :=
    fun a => Finset.le_sup (Finset.mem_univ a)
  obtain ⟨hg,hh⟩ := generic_certificate (F := F) _ box_downClosed vp hz
    (fullSlice slice D) ord f sys.tests ht href.sparse
    (by simpa using hℓ) href.attained hmax hD' hraw
  refine ⟨r, hl, ?_, ?_, knownReduced_good hraw hh⟩
  · rw [hp]
    exact hg.common
  · rw [hp]
    intro a
    obtain ⟨b,hb,hn⟩ := hg.attained a
    refine ⟨b,hb,?_⟩
    change knownReduced slice' (mapTests φ sys.tests) (grouped ord) b ≠ 0
    rw [knownReduced_move hraw]
    exact moved_nonzero _ hn

end WSlope.Global

end

/-!
# Vanishing of every internal coefficient

If the unshifted equation vanishes at a given order for every internal
translate, then its entire coefficient polynomial in the translation
variables vanishes. We use the shift identity in reverse and set the
internal variables to zero. This argument requires an infinite ground
field to pass from pointwise evaluations to polynomial identities.
-/

noncomputable section

namespace WSlope.Raw

open MvPolynomial

variable {σ μ ι β K R : Type} [Field K] [Fintype σ] [Fintype β]

omit [Fintype σ] in
theorem constant_shift_ring [CommRing R] (x : μ → R) (f : MvPolynomial μ R) :
    coeff 0 (WeightedCube.shift x f) = MvPolynomial.eval x f := by
  have he : MvPolynomial.constantCoeff.comp (WeightedCube.shift x) = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp [WeightedCube.shift]
  exact RingHom.congr_fun he f

theorem inspect_base (pos : σ ↪ (μ →₀ Nat)) (vp : β ↪ (μ →₀ Nat))
    (hb : ∃ b, vp b = 0) (P : Nat) (h : σ → Polynomial K)
    (f : ι → Test σ K) (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    (a : ι) (k : Nat) :
    coeff 0 ((inspect pos P h (f a)).coeff k) = (evalSlice P h (f a)).coeff k := by
  obtain ⟨b,hb⟩ := hb
  have he := components_reduced pos vp P h (fun _ => k) f tests ht a
  rw [← he, ← hb, bundle_coeff, components, expanded_zero pos vp f tests ht b hb]

theorem inspect_value_zero (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (P : Nat) (h : σ → Polynomial K) (f : Test σ K) (k : Nat) (r : μ → K)
    (hh : coeff 0 ((inspect pos P (translateVec pos (Polynomial.C ∘ r) h) f).coeff k) = 0) :
    MvPolynomial.eval (C ∘ r) ((inspect pos P h f).coeff k) = 0 := by
  have he := inspect_coeff pos hd (-r) P (translateVec pos (Polynomial.C ∘ r) h) f k
  have hn : Polynomial.C ∘ (-r) = -(Polynomial.C ∘ r) := by
    funext i
    simp
  rw [hn, translateVec_compose _ hd, neg_add_cancel, translateVec_zero] at he
  have hc := congrArg (coeff 0) he
  unfold pullRows shiftRows at hc
  rw [MvPolynomial.coeff_map, hh, map_zero, neg_neg, constant_shift_ring] at hc
  exact hc.symm

theorem inspect_vanish [Infinite K] (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (hb : ∃ b, vp b = 0)
    (P : Nat) (h : σ → Polynomial K) (f : ι → Test σ K)
    (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    (a : ι) (k : Nat)
    (hz : ∀ r, (evalSlice P (translateVec pos (Polynomial.C ∘ r) h) (f a)).coeff k = 0) :
    (inspect pos P h (f a)).coeff k = 0 := by
  let S := Set.range (C : K →+* Test σ K)
  have hs : S.Infinite := Set.infinite_range_of_injective (C_injective σ K)
  apply MvPolynomial.funext_set (fun _ => S) (fun _ => hs)
  intro x hx
  have hr : ∀ i, ∃ y : K, C y = x i := fun i => hx i (Set.mem_univ i)
  choose r hr using hr
  have he : x = C ∘ r := (funext hr).symm
  rw [map_zero, he]
  apply inspect_value_zero pos hd
  rw [inspect_base pos vp hb P _ f tests ht]
  exact hz r

theorem expanded_vanish [Infinite K] (pos : σ ↪ (μ →₀ Nat)) (hd : DownClosed pos)
    (vp : β ↪ (μ →₀ Nat)) (hb : ∃ b, vp b = 0)
    (P : Nat) (h : σ → Polynomial K) (f : ι → Test σ K)
    (tests : ι × β → Test σ K) (ht : Expanded pos vp f tests)
    (a : ι) (k : Nat)
    (hz : ∀ r, (evalSlice P (translateVec pos (Polynomial.C ∘ r) h) (f a)).coeff k = 0)
    (b : β) :
    (evalSlice P h (tests (a,b))).coeff k = 0 := by
  have he := components_reduced pos vp P h (fun _ => k) f tests ht a
  rw [inspect_vanish pos hd vp hb P h f tests ht a k hz] at he
  have hc := congrArg (coeff (vp b)) he
  rw [bundle_coeff, coeff_zero] at hc
  exact hc

end WSlope.Raw

end

/-!
# Choosing the unshifted orders

At every displacement we know a finite bound on the location of some
nonzero noisy coefficient, using a maximal noise monomial. Minimize this
order over all numerical displacements separately for each raw test.
Over an infinite field the minima are attained simultaneously, and all
lower coefficients of the expanded system vanish as polynomials.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial Raw

variable {P s d : Nat} {σ μ ι β K : Type} [Field K]

theorem trunc_eval (slice : Slice P σ K) (f : Test σ K) :
    evalSlice P (truncSeries slice) f = atCenter slice f := by
  unfold evalSlice atCenter
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext x
  simp [truncSeries, centerInput, Polynomial.map_sum]

theorem some_center_order [Fintype σ] (slice : Slice P σ K) (f : Test σ K) (hf : f ≠ 0) :
    ∃ k, (atCenter slice f).coeff k ≠ 0 := by
  classical
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image f.support mass (support_nonempty.mpr hf)
  refine ⟨mass m * P, ?_⟩
  intro hz
  have ht := maximal_noise P (truncSeries slice) f m hm hmax
  rw [trunc_eval, hz, coeff_zero] at ht
  exact mem_support_iff.mp hm ht.symm

variable [Fintype μ] [DecidableEq μ]

def Unshifted (A : Full P d μ K) (e : Block s μ)
    (f : ι → Test (Local s d) K) (ord : ι → Nat) : Prop :=
  ∀ θ : μ → K, LowerAt (centerPart e (observe s (moved A θ))) f ord

theorem choose_orders (A : Full P d μ K) (e : Block s μ)
    (f : ι → Test (Local s d) K) (hf : ∀ a, f a ≠ 0) :
    ∃ ord, Unshifted A e f ord ∧
      ∀ a, ∃ θ, knownReduced (centerPart e (observe s (moved A θ))) f ord a ≠ 0 := by
  classical
  let p := fun (a : ι) (k : Nat) => ∃ θ : μ → K,
    (atCenter (centerPart e (observe s (moved A θ))) (f a)).coeff k ≠ 0
  have hp : ∀ a, ∃ k, p a k := by
    intro a
    obtain ⟨k,hk⟩ := some_center_order (centerPart e (observe s (moved A 0))) (f a) (hf a)
    exact ⟨k,0,hk⟩
  let ord := fun a => Nat.find (hp a)
  refine ⟨ord,?_,fun a => Nat.find_spec (hp a)⟩
  intro θ a k hk
  by_contra hn
  exact Nat.find_min (hp a) hk ⟨θ,hn⟩

theorem common_orders [Finite ι] (A : Full P d μ K) (e : Block s μ)
    (f : ι → Test (Local s d) K) (hf : ∀ a, f a ≠ 0) :
    ∃ ord, Unshifted A e f ord ∧ HoldsOpen (fun θ =>
      ∀ a, knownReduced (centerPart e (observe s (moved A θ))) f ord a ≠ 0) := by
  obtain ⟨ord,hu,ht⟩ := choose_orders A e f hf
  refine ⟨ord,hu,holdsOpen_all ?_⟩
  intro a
  obtain ⟨θ,hθ⟩ := ht a
  rw [← lead_eval] at hθ
  apply (holdsOpen_nonzero _ (MvPolynomial.eval θ) hθ).mono
  intro r hr
  rw [← lead_eval]
  exact hr

variable [Infinite K]

theorem Unshifted.universal {A : Full P d μ K} {e : Block s μ}
    {f : ι → Test (Local s d) K} {ord : ι → Nat}
    (hu : Unshifted A e f ord) : UniversalLower A e f ord := by
  intro a k hk
  let v := fun _ : ι => k
  change knownReduced (centerPart e (observe s (genericTable A))) (mapTests C f) v a = 0
  apply MvPolynomial.ext
  intro m
  apply MvPolynomial.funext
  intro r
  rw [MvPolynomial.coeff_zero, map_zero, ← MvPolynomial.coeff_map]
  change coeff m (mapTests (MvPolynomial.eval r) (lead A e f v) a) = 0
  rw [lead_eval, knownReduced, show v a = k from rfl, hu r a k hk, coeff_zero]

theorem Unshifted.expanded [Fintype β] {A : Full P d μ K} {e : Block s μ}
    {f : ι → Test (Local s d) K} {ord : ι → Nat}
    (hu : Unshifted A e f ord)
    (vp : β ↪ (Fin s →₀ Nat)) (hz : ∃ b, vp b = 0)
    (tests : ι × β → Test (Local s d) K)
    (ht : Expanded (box (Fin s) d) vp f tests) :
    UniversalLower A e tests (grouped ord) := by
  apply Unshifted.universal
  rintro θ ⟨a,b⟩ k hk
  rw [← trunc_eval]
  apply expanded_vanish _ box_downClosed vp hz _ _ f tests ht
  intro r
  rw [trunc_shift, trunc_eval, ← shiftSlice_eq, moved_compose]
  exact hu _ a k hk

end WSlope.Global

end
