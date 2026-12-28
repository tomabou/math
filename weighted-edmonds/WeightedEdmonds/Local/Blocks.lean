import Mathlib.Algebra.BigOperators.Fin
import WeightedEdmonds.Local.Expansions

/-!
# Recovering a coefficient from a local block avoiding one external label

A block uses s labels. Its proper rows have at most s-1 labels, leaving
space for one positive external exponent in the sparse input. For a known
output row we also construct a block covering all its labels but the one
currently moving.
-/

noncomputable section

namespace WSlope.Global

variable {μ : Type} {s d : Nat} [Fintype μ] [DecidableEq μ]

abbrev Block (s : Nat) (μ : Type) := Fin s ↪ μ
abbrev Local (s d : Nat) := Exponents (Fin s) d

def insertLocal (e : Block s μ) (u : Local s d) : Exponents μ d :=
  Function.extend e u 0

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem insertLocal_apply (e : Block s μ) (u : Local s d) (i : Fin s) :
    insertLocal e u (e i) = u i :=
  e.injective.extend_apply u 0 i

omit [Fintype μ] [DecidableEq μ] in
theorem insertLocal_zero (e : Block s μ) (u : Local s d)
    {i : μ} (hi : i ∉ Set.range e) : insertLocal e u i = 0 :=
  Function.extend_apply' (f := e) u (0 : Exponents μ d) i hi

theorem insertLocal_card (e : Block s μ) (u : Local s d) :
    (supp (insertLocal e u)).card ≤ (supp u).card := by
  have he : supp (insertLocal e u) ⊆ (supp u).image e := by
    intro i hi
    have hn := (supp_mem _ _).mp hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [insertLocal_apply] at hn
      exact Finset.mem_image.mpr ⟨j,(supp_mem _ _).mpr hn,rfl⟩
    · exact False.elim (hn (insertLocal_zero e u h))
  exact (Finset.card_le_card he).trans Finset.card_image_le

theorem local_card (u : Local s d) : (supp u).card ≤ s := by
  simpa using Finset.card_le_univ (supp u)

theorem proper_card (u : Local s d) (hu : proper (box (Fin s) d) u) :
    (supp u).card < s := by
  obtain ⟨i,hi⟩ := hu
  have hz : u i = 0 := Fin.ext hi
  have hs : supp u ⊆ Finset.univ.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ j⟩
    intro he
    subst j
    exact (supp_mem _ _).mp hj hz
  have h := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  have := i.isLt
  omega

theorem update_card (u : Exponents μ d) (j : μ) (a : Fin (d+1)) :
    (supp (Function.update u j a)).card ≤ (supp u).card + 1 := by
  apply (Finset.card_le_card (t := insert j (supp u)) _).trans (Finset.card_insert_le _ _)
  intro x hx
  by_cases he : x = j
  · exact Finset.mem_insert.mpr (Or.inl he)
  · have hn := (supp_mem _ _).mp hx
    rw [Function.update_of_ne he] at hn
    exact Finset.mem_insert.mpr (Or.inr ((supp_mem _ _).mpr hn))

def storedIndex (e : Block s μ) (u : Local s d) : SparseIndex s d μ :=
  ⟨insertLocal e u, (insertLocal_card e u).trans (local_card u)⟩

def properIndex (e : Block s μ) (j : μ) (a : Fin (d+1))
    (u : {u : Local s d // proper (box (Fin s) d) u}) : SparseIndex s d μ :=
  ⟨Function.update (insertLocal e u.val) j a,
    (update_card _ _ _).trans
      (Nat.succ_le_of_lt (lt_of_le_of_lt (insertLocal_card e _) (proper_card _ u.property)))⟩

/-- The selected block avoids the moving label and contains the support of
the output coefficient away from that label. -/
def Covers (e : Block s μ) (j : μ) (a : SparseIndex s d μ) : Prop :=
  j ∉ Set.range e ∧ ∀ i, i ≠ j → a.val i ≠ 0 → i ∈ Set.range e

theorem exists_cover (hs : s < Fintype.card μ) (j : μ) (a : SparseIndex s d μ) :
    ∃ e : Block s μ, Covers e j a := by
  have hsub : (supp a.val).erase j ⊆ Finset.univ.erase j :=
    Finset.erase_subset_erase _ (Finset.subset_univ _)
  have hn : ((supp a.val).erase j).card ≤ s :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans a.property
  have hm : s ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨t,hl,hu,ht⟩ := Finset.exists_subsuperset_card_eq hsub hn hm
  let u := (Finset.equivFinOfCardEq ht).symm
  let e : Block s μ := u.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  refine ⟨e,?_,?_⟩
  · rintro ⟨i,hi⟩
    have hi' : e i ∈ t := (u i).property
    exact (Finset.mem_erase.mp (hu hi')).1 hi
  · intro i hi hne
    have hi' : i ∈ t := hl (Finset.mem_erase.mpr ⟨hi, (supp_mem _ _).mpr hne⟩)
    refine ⟨u.symm ⟨i,hi'⟩,?_⟩
    exact congrArg Subtype.val (u.apply_symm_apply ⟨i,hi'⟩)

def chooseBlock (hs : s < Fintype.card μ) (j : μ)
    (a : SparseIndex s d μ) : Block s μ :=
  Classical.choose (exists_cover hs j a)

theorem chooseBlock_covers (hs : s < Fintype.card μ) (j : μ)
    (a : SparseIndex s d μ) : Covers (chooseBlock hs j a) j a :=
  Classical.choose_spec (exists_cover hs j a)

omit [DecidableEq μ] in
theorem covers_restrict {e : Block s μ} {j : μ} {a : SparseIndex s d μ}
    (hc : Covers e j a) {x : μ} (hx : x ≠ j) :
    insertLocal e (a.val ∘ e) x = a.val x := by
  by_cases h : x ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [insertLocal_apply]
    rfl
  · rw [insertLocal_zero e _ h]
    exact (Classical.byContradiction fun hn => h (hc.2 x hx hn)).symm

theorem covers_update {e : Block s μ} {j : μ} {a : SparseIndex s d μ}
    (hc : Covers e j a) (v : Fin (d+1)) :
    Function.update (insertLocal e (a.val ∘ e)) j v = Function.update a.val j v := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, covers_restrict hc hi]

end WSlope.Global

end

/-!
# A single moving coordinate

The row of a translation matrix for a single coordinate has support only
on monomials with the same exponents in every other coordinate. Its action
therefore needs at most d+1 table entries even though the proof compares
it to a full box transformation.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {μ K : Type} [CommRing K] [Nontrivial K] {d : Nat}

theorem fixed_coordinate (r : μ → K) (i : μ) (hi : r i = 0)
    (m n : μ →₀ Nat) (c : K)
    (hne : coeff m (WeightedCube.shift r (monomial n c)) ≠ 0) : m i = n i := by
  apply Nat.le_antisymm
  · exact (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans
      (shift_monomial_degree r n c i)
  · have ht : monomial n c = monomial (n.erase i) c * X i ^ n i := by
      rw [← monomial_add_single, Finsupp.erase_add_single]
    by_contra hl
    have hs : ¬ Finsupp.single i (n i) ≤ m := by
      intro hs
      apply hl
      have he := hs i
      simpa using he
    apply hne
    rw [ht, map_mul, map_pow, WeightedCube.shift, MvPolynomial.eval₂Hom_X', hi, map_zero,
      add_zero, X_pow_eq_monomial, coeff_mul_monomial', if_neg hs]

variable [Fintype μ] [DecidableEq μ]

def oneCoord (j : μ) (z : K) : μ → K := fun i => if i = j then z else 0

theorem oneCoord_support (j : μ) (z : K) (a b : Exponents μ d)
    (h : shiftEntry (box μ d) (oneCoord j z) a b ≠ 0) :
    Function.update a j (b j) = b := by
  funext i
  by_cases hi : i = j
  · subst i
    exact Function.update_self _ _ _
  rw [Function.update_of_ne hi]
  have hz : oneCoord j z i = 0 := if_neg hi
  have he := fixed_coordinate _ i hz (box μ d a) (box μ d b) 1 h
  exact Fin.ext he

def singleRow (j : μ) (z : K) (a : Exponents μ d)
    (values : Fin (d+1) → K) : K :=
  ∑ b, shiftEntry (box μ d) (oneCoord j z) a (Function.update a j b) * values b

theorem singleRow_eq (j : μ) (z : K) (a : Exponents μ d)
    (v : Exponents μ d → K) :
    singleRow j z a (fun b => v (Function.update a j b)) =
      translateVec (box μ d) (oneCoord j z) v a := by
  let e := fun b => Function.update a j b
  have hi : Function.Injective e := by
    intro b c h
    simpa [e] using congrFun h j
  unfold singleRow translateVec transformVec
  apply Fintype.sum_of_injective e hi
  · intro b hb
    have hz : shiftEntry (box μ d) (oneCoord j z) a b = 0 := by
      by_contra hn
      exact hb ⟨b j, oneCoord_support j z a b hn⟩
    rw [hz, zero_mul]
  · intro b
    rfl

end WSlope.Global

end

/-!
# Reading the input of the line solver and using its output

The entire constant slice and the proper rows in each positive external
degree use only stored entries. After completion the block gives all
d+1 coefficients needed by a single-coordinate shift of each requested row.
-/

noncomputable section

namespace WSlope.Global

variable {P s d : Nat} {μ K : Type} [Fintype μ] [DecidableEq μ]

abbrev Known (s d : Nat) := proper (box (Fin s) d)

def centerPart (e : Block s μ) (B : Sparse P s d μ K) : Slice P (Local s d) K :=
  fun b u => B b (storedIndex e u)

def positivePart (j : μ) (e : Block s μ) (A : Full P d μ K) :
    Table P d (Local s d → K) :=
  fun i u => A i.1 (Function.update (insertLocal e u) j i.2.succ)

def visiblePart (j : μ) (e : Block s μ) (B : Sparse P s d μ K) :
    PartialRows (Known s d) P d K :=
  fun i u => B i.1 (properIndex e j i.2.succ u)

theorem visiblePart_eq (j : μ) (e : Block s μ) (A : Full P d μ K) :
    visiblePart j e (observe s A) =
      restrictRows (Known s d) (positivePart j e A) := rfl

def blockValues (e : Block s μ) (a : SparseIndex s d μ) (b : Fin P)
    (B : Sparse P s d μ K) (H : Table P d (Local s d → K)) (v : Fin (d+1)) : K :=
  Fin.cases (centerPart e B b (a.val ∘ e))
    (fun i : Fin d => H (b,i) (a.val ∘ e)) v

theorem covers_zero {e : Block s μ} {j : μ} {a : SparseIndex s d μ}
    (hc : Covers e j a) :
    insertLocal e (a.val ∘ e) = Function.update a.val j 0 := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self, insertLocal_zero e _ hc.1]
  · rw [Function.update_of_ne hi, covers_restrict hc hi]

theorem blockValues_eq {e : Block s μ} {j : μ} {a : SparseIndex s d μ}
    (hc : Covers e j a) (b : Fin P) (A : Full P d μ K) :
    blockValues e a b (observe s A) (positivePart j e A) =
      fun v => A b (Function.update a.val j v) := by
  funext v
  cases v using Fin.cases with
  | zero =>
    change A b (insertLocal e (a.val ∘ e)) = _
    rw [covers_zero hc]
  | succ i =>
    change A b (Function.update (insertLocal e (a.val ∘ e)) j i.succ) = _
    rw [covers_update hc]

section Translate

variable [CommRing K] [Nontrivial K]

def moved (A : Full P d μ K) (r : μ → K) : Full P d μ K :=
  fun b => translateVec (box μ d) r (A b)

def assembled (hs : s < Fintype.card μ) (j : μ) (z : K)
    (B : Sparse P s d μ K) (read : Block s μ → Table P d (Local s d → K)) :
    Sparse P s d μ K :=
  fun b a =>
    let e := chooseBlock hs j a
    singleRow j z a.val (blockValues e a b B (read e))

theorem assembled_eq (hs : s < Fintype.card μ) (j : μ) (z : K)
    (A : Full P d μ K) (read : Block s μ → Table P d (Local s d → K))
    (hr : ∀ e : Block s μ, j ∉ Set.range e → read e = positivePart j e A) :
    assembled hs j z (observe s A) read = observe s (moved A (oneCoord j z)) := by
  funext b a
  let e := chooseBlock hs j a
  have hc := chooseBlock_covers hs j a
  change singleRow j z a.val (blockValues e a b (observe s A) (read e)) = _
  rw [hr e hc.1, blockValues_eq hc]
  exact singleRow_eq j z a.val (A b)

theorem moved_compose (A : Full P d μ K) (r t : μ → K) :
    moved (moved A r) t = moved A (t+r) := by
  funext b
  exact translateVec_compose _ box_downClosed t r (A b)

omit [Nontrivial K] in
theorem moved_zero (A : Full P d μ K) : moved A 0 = A := by
  funext b
  exact translateVec_zero _ (A b)

end Translate

end WSlope.Global

end

/-!
# State specialization and explicit hypotheses for local evaluation

A line system contains only the test family and its finite search ranges.
The predicate Ready separates the numerical good-point condition at the
starting data from lower-order vanishing on the permitted formal paths.
Neither the exact completion nor an order vector is part of the stored state.
-/

noncomputable section

namespace WSlope.Global

open Polynomial

variable {P s d : Nat} {μ ι K L : Type} [Fintype μ] [DecidableEq μ]

section Maps

variable [CommRing K] [CommRing L]

def mapFull (φ : K →+* L) (A : Full P d μ K) : Full P d μ L :=
  fun b a => φ (A b a)

def mapSparse (φ : K →+* L) (B : Sparse P s d μ K) : Sparse P s d μ L :=
  fun b a => φ (B b a)

omit [DecidableEq μ] in
theorem map_observe (φ : K →+* L) (s : Nat) (A : Full P d μ K) :
    mapSparse φ (observe s A) = observe s (mapFull φ A) := rfl

theorem map_moved (φ : K →+* L) (A : Full P d μ K) (r : μ → K) :
    mapFull φ (moved A r) = moved (mapFull φ A) (φ ∘ r) := by
  funext b
  exact map_translateVec φ _ _ _

theorem map_centerPart (φ : K →+* L) (e : Block s μ) (B : Sparse P s d μ K) :
    mapSlice φ (centerPart e B) = centerPart e (mapSparse φ B) := rfl

omit [DecidableEq μ] [Fintype μ] in
theorem mapFull_ground (φ : Polynomial K →+* K) (hφ : ∀ x, φ (C x) = x)
    (A : Full P d μ K) : mapFull φ (mapFull C A) = A := by
  funext b a
  exact hφ _

def formal (A : Full P d μ K) (r : μ → Polynomial K) : Full P d μ (Polynomial K) :=
  moved (mapFull C A) r

theorem specialize_formal (φ : Polynomial K →+* K) (hφ : ∀ x, φ (C x) = x)
    (A : Full P d μ K) (r : μ → Polynomial K) :
    mapFull φ (formal A r) = moved A (φ ∘ r) := by
  unfold formal
  rw [map_moved, mapFull_ground φ hφ]

theorem formal_origin (A : Full P d μ K) (r : μ → Polynomial K)
    (hr : constantCoeff ∘ r = 0) : mapFull constantCoeff (formal A r) = A := by
  rw [specialize_formal _ (fun x => by simp), hr, moved_zero]

theorem center_origin (e : Block s μ) (A : Full P d μ K) (r : μ → Polynomial K)
    (hr : constantCoeff ∘ r = 0) :
    mapSlice constantCoeff (centerPart e (observe s (formal A r))) =
      centerPart e (observe s A) := by
  rw [map_centerPart, map_observe, formal_origin A r hr]

end Maps

variable [Field K]

structure System (s d : Nat) (ι K : Type) [Field K] where
  tests : ι → Test (Local s d) K
  peers : ι → List ι
  bound : Nat

def System.raised (sys : System s d ι K) := mapTests C sys.tests

theorem System.origin (sys : System s d ι K) :
    mapTests constantCoeff sys.raised = sys.tests := by
  funext r
  apply MvPolynomial.ext
  intro m
  simp only [System.raised, mapTests, MvPolynomial.coeff_map]
  simp

/-- The reference is a genuine good numerical slice with a normalization
order vector specific to the block. -/
def Reference (sys : System s d ι K) (A : Full P d μ K)
    (j : μ) (e : Block s μ) (ord : ι → Nat) : Prop :=
  ∃ D : Local s d → Tail K,
    Guards (centerPart e (observe s A)) (positivePart j e A) D sys.tests ord
      sys.peers sys.bound ∧
    Good (Known s d) (exactReduced (centerPart e (observe s A))
      (positivePart j e A) D sys.tests ord)

/-- A single path needs only the lower coefficients to vanish, with no
nonzero-minor condition at any intermediate or final point. -/
def Along (sys : System s d ι K) (A : Full P d μ K)
    (j : μ) (e : Block s μ) (ord : ι → Nat) (r : μ → Polynomial K) : Prop :=
  ∃ D : Local s d → Tail (Polynomial K),
    RawLower (centerPart e (observe s (formal A r))) (positivePart j e (formal A r))
      D sys.raised ord

/-- The assumptions used to evaluate the sparse state at any target. -/
def Ready (sys : System s d ι K) (A : Full P d μ K) : Prop :=
  ∀ (j : μ) (e : Block s μ), j ∉ Set.range e →
    ∃ ord, Reference sys A j e ord ∧
      ∀ r, constantCoeff ∘ r = 0 → Along sys A j e ord r

end WSlope.Global

end

/-!
# External displacement as a polynomial block

A coefficient with zero exponent in the moving coordinate is updated by
ordinary polynomial evaluation in that coordinate. This connects an arbitrary
global displacement to the external line used by local reconstruction.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {μ K : Type} [CommRing K] [DecidableEq μ] {P s d : Nat}

theorem shift_fixed (j : μ) (z : K) (n : μ →₀ Nat) (c : K) (hn : n j = 0) :
    WeightedCube.shift (oneCoord j z) (monomial n c) = monomial n c := by
  rw [monomial_eq, map_mul, WeightedCube.shift_C, Finsupp.prod, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have he : i ≠ j := fun hij => Finsupp.mem_support_iff.mp hi (hij.symm ▸ hn)
  have hz : oneCoord j z i = 0 := if_neg he
  rw [map_pow, WeightedCube.shift, eval₂Hom_X', hz, map_zero, add_zero]

theorem single_shift_factor (j : μ) (z : K) (n : μ →₀ Nat) (a : Nat) (hn : n j = 0) :
    coeff n (WeightedCube.shift (oneCoord j z) (monomial (n + Finsupp.single j a) 1)) =
      z ^ a := by
  have he : ∀ f : MvPolynomial μ K, coeff n (monomial n 1 * f) = constantCoeff f := by
    intro f
    simpa using (coeff_monomial_mul (0 : μ →₀ Nat) n (1 : K) f)
  rw [monomial_add_single, map_mul, shift_fixed j z n 1 hn, map_pow, he, map_pow]
  simp [WeightedCube.shift, oneCoord]

variable [Fintype μ]

theorem box_update (j : μ) (u : Exponents μ d)
    (hu : u j = 0) (a : Fin (d+1)) :
    box μ d (Function.update u j a) = box μ d u + Finsupp.single j a.val := by
  apply Finsupp.ext
  intro i
  by_cases hi : i = j
  · subst i
    simp [hu]
  · simp [Function.update_of_ne hi, Ne.symm hi]

theorem singleRow_external (j : μ) (z : K) (u : Exponents μ d)
    (hu : u j = 0) (values : Fin (d+1) → K) :
    singleRow j z u values = ∑ a, values a * z ^ a.val := by
  unfold singleRow
  apply Finset.sum_congr rfl
  intro a _
  have hm : box μ d u j = 0 := by simp [hu]
  rw [shiftEntry, box_update j u hu a, single_shift_factor j z _ _ hm, mul_comm]

variable [Nontrivial K]

theorem external_slice (A : Full P d μ K) (e : Block s μ)
    (j : μ) (hj : j ∉ Set.range e) (z : K) :
    centerPart e (observe s (moved A (oneCoord j z))) =
      evalLine (centerPart e (observe s A)) (positivePart j e A) z := by
  funext b u
  let a := insertLocal e u
  have ha : a j = 0 := insertLocal_zero e u hj
  have hz : Function.update a j 0 = a := by
    rw [← ha, Function.update_eq_self]
  change translateVec (box μ d) (oneCoord j z) (A b) a = _
  rw [← singleRow_eq, singleRow_external _ _ _ ha, Fin.sum_univ_succ, hz]
  simp only [Fin.val_zero, pow_zero, mul_one]
  rfl

end WSlope.Global

end

/-!
# Composition of all local reconstruction steps

The induction invariant is equality with the sparse restriction of the full
formal translate by the coordinates processed so far.
-/

noncomputable section

namespace WSlope.Global

open Polynomial

variable {P s d : Nat} {μ ι K : Type} [Fintype μ] [DecidableEq μ]
variable [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

def completeBlock (sys : System s d ι K) (j : μ) (B : Sparse P s d μ (Polynomial K))
    (e : Block s μ) : Table P d (Local s d → Polynomial K) :=
  (polynomialLine (Known s d) (centerPart e B) sys.raised
    sys.peers sys.bound (visiblePart j e B)).getD 0

theorem completeBlock_eq (sys : System s d ι K) (A : Full P d μ K)
    (hrdy : Ready sys A) (j : μ) (e : Block s μ) (hj : j ∉ Set.range e)
    (r : μ → Polynomial K) (hr : constantCoeff ∘ r = 0) :
    completeBlock sys j (observe s (formal A r)) e = positivePart j e (formal A r) := by
  obtain ⟨ord,⟨D₀,hg,hi⟩,hp⟩ := hrdy j e hj
  obtain ⟨D,hl⟩ := hp r hr
  have he := center_origin e A r hr
  rw [← he, ← sys.origin] at hg hi
  unfold completeBlock
  rw [visiblePart_eq, polynomialLine_eq (Known s d) hg hi hl]
  rfl

def advance (hs : s < Fintype.card μ) (sys : System s d ι K)
    (z : μ → Polynomial K) (B : Sparse P s d μ (Polynomial K)) (j : μ) :
    Sparse P s d μ (Polynomial K) :=
  assembled hs j (z j) B (completeBlock sys j B)

theorem advance_eq (hs : s < Fintype.card μ) (sys : System s d ι K)
    (A : Full P d μ K) (hrdy : Ready sys A) (z r : μ → Polynomial K)
    (hr : constantCoeff ∘ r = 0) (j : μ) :
    advance hs sys z (observe s (formal A r)) j =
      observe s (formal A (oneCoord j (z j) + r)) := by
  have hh := assembled_eq hs j (z j) (formal A r) (completeBlock sys j _)
    (fun e hj => completeBlock_eq sys A hrdy j e hj r hr)
  exact hh.trans (congrArg (observe s) (moved_compose (mapFull C A) r (oneCoord j (z j))))

def accumulated (z : μ → Polynomial K) (js : List μ) : μ → Polynomial K :=
  (js.map fun j => oneCoord j (z j)).sum

omit [Fintype μ] [DecidableEq K] in
theorem zero_step (z r : μ → Polynomial K)
    (hz : constantCoeff ∘ z = 0) (hr : constantCoeff ∘ r = 0) (j : μ) :
    constantCoeff ∘ (oneCoord j (z j) + r) = 0 := by
  funext i
  have hri : constantCoeff (r i) = 0 := congrFun hr i
  have hzj : constantCoeff (z j) = 0 := congrFun hz j
  simp only [Function.comp_apply, Pi.add_apply, oneCoord, map_add, apply_ite constantCoeff,
    hri, hzj, map_zero, ite_self, zero_add, Pi.zero_apply]

theorem advance_list (hs : s < Fintype.card μ) (sys : System s d ι K)
    (A : Full P d μ K) (hrdy : Ready sys A)
    (z : μ → Polynomial K) (hz : constantCoeff ∘ z = 0) (js : List μ)
    (r : μ → Polynomial K) (hr : constantCoeff ∘ r = 0) :
    js.foldl (advance hs sys z) (observe s (formal A r)) =
      observe s (formal A (accumulated z js + r)) := by
  induction js generalizing r with
  | nil => simp [accumulated]
  | cons j js ih =>
    rw [List.foldl_cons, advance_eq hs sys A hrdy z r hr j,
      ih _ (zero_step z r hz hr j)]
    have he : accumulated z (j :: js) = oneCoord j (z j) + accumulated z js := by
      simp [accumulated]
    rw [he, add_assoc, add_left_comm (accumulated z js)]

omit [DecidableEq K] in
theorem accumulated_all (z : μ → Polynomial K) :
    accumulated z Finset.univ.toList = z := by
  unfold accumulated
  rw [Finset.sum_map_toList]
  funext i
  rw [Finset.sum_apply]
  simp [oneCoord]

def sweep (hs : s < Fintype.card μ) (sys : System s d ι K)
    (B : Sparse P s d μ K) (z : μ → Polynomial K) :
    Sparse P s d μ (Polynomial K) :=
  Finset.univ.toList.foldl (advance hs sys z) (mapSparse C B)

theorem sweep_eq (hs : s < Fintype.card μ) (sys : System s d ι K)
    (A : Full P d μ K) (hrdy : Ready sys A)
    (z : μ → Polynomial K) (hz : constantCoeff ∘ z = 0) :
    sweep hs sys (observe s A) z = observe s (formal A z) := by
  have he := advance_list hs sys A hrdy z hz Finset.univ.toList 0
    (by funext i; simp)
  rw [accumulated_all, add_zero] at he
  have ho : formal A 0 = mapFull C A := moved_zero _
  rw [ho] at he
  exact he

end WSlope.Global

end

/-!
# Universal lower bounds specialize along every chart

Use algebraically independent displacement variables in all input labels.
The assumed lower bounds are literal polynomial coefficient identities at
that generic displacement. Any substitution of displacement polynomials
preserves them, including the path variable and the external variable.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {P s d : Nat} {σ ι μ K L R : Type}
variable [CommRing K] [CommRing L] [CommRing R]

def LowerAt (slice : Slice P σ K) (tests : ι → Test σ K) (ord : ι → Nat) : Prop :=
  ∀ a k, k < ord a → (atCenter slice (tests a)).coeff k = 0

theorem map_lower (φ : K →+* L) (slice : Slice P σ K) (tests : ι → Test σ K)
    (ord : ι → Nat) (h : LowerAt slice tests ord) :
    LowerAt (mapSlice φ slice) (mapTests φ tests) ord := by
  intro a k hk
  unfold mapTests
  rw [← map_center, Polynomial.coeff_map, h a k hk, map_zero]

theorem map_tests_comp (φ : K →+* L) (ψ : L →+* R) (f : ι → Test σ K) :
    mapTests ψ (mapTests φ f) = mapTests (ψ.comp φ) f := by
  funext a
  apply MvPolynomial.ext
  intro m
  simp only [mapTests, MvPolynomial.coeff_map, RingHom.comp_apply]

theorem map_full_comp (φ : K →+* L) (ψ : L →+* R) (A : Full P d μ K) :
    mapFull ψ (mapFull φ A) = mapFull (ψ.comp φ) A := rfl

variable [Fintype μ] [DecidableEq μ]

def genericTable (A : Full P d μ K) : Full P d μ (MvPolynomial μ K) :=
  moved (mapFull C A) X

def UniversalLower (A : Full P d μ K) (e : Block s μ)
    (tests : ι → Test (Local s d) K) (ord : ι → Nat) : Prop :=
  LowerAt (centerPart e (observe s (genericTable A))) (mapTests C tests) ord

theorem genericTable_at (φ : K →+* L) (r : μ → L) (A : Full P d μ K) :
    mapFull (MvPolynomial.eval₂Hom φ r) (genericTable A) = moved (mapFull φ A) r := by
  have he : (MvPolynomial.eval₂Hom φ r).comp C = φ :=
    RingHom.ext fun a => MvPolynomial.eval₂Hom_C φ r a
  have hx : MvPolynomial.eval₂Hom φ r ∘ X = r :=
    funext fun i => MvPolynomial.eval₂Hom_X' φ r i
  rw [genericTable, map_moved, map_full_comp, he, hx]

theorem lower_at_shift (φ : K →+* L) (r : μ → L) (A : Full P d μ K)
    (e : Block s μ) (tests : ι → Test (Local s d) K) (ord : ι → Nat)
    (h : UniversalLower A e tests ord) :
    LowerAt (centerPart e (observe s (moved (mapFull φ A) r))) (mapTests φ tests) ord := by
  have he : (MvPolynomial.eval₂Hom φ r).comp C = φ :=
    RingHom.ext fun a => MvPolynomial.eval₂Hom_C φ r a
  have hs := map_lower (MvPolynomial.eval₂Hom φ r) _ _ _ h
  rw [map_centerPart, map_observe, genericTable_at, map_tests_comp, he] at hs
  exact hs

omit [Fintype μ] in
theorem positive_map (φ : K →+* L) (j : μ) (e : Block s μ) (A : Full P d μ K) :
    positivePart j e (mapFull φ A) = mapTable φ (positivePart j e A) := rfl

/-- The global identities remain true after a path displacement r and one
additional independent displacement of the external coordinate j. -/
theorem lower_at_external [Nontrivial L] (φ : K →+* L) (r : μ → L) (A : Full P d μ K)
    (e : Block s μ) (tests : ι → Test (Local s d) K) (ord : ι → Nat)
    (h : UniversalLower A e tests ord) (j : μ) (hj : j ∉ Set.range e) :
    let B := moved (mapFull φ A) r
    LowerAt (evalLine (mapSlice Polynomial.C (centerPart e (observe s B)))
      (mapTable Polynomial.C (positivePart j e B)) Polynomial.X)
      (mapTests Polynomial.C (mapTests φ tests)) ord := by
  let B := moved (mapFull φ A) r
  let z : μ → Polynomial L := oneCoord j Polynomial.X
  have hx := lower_at_shift (L := Polynomial L) (Polynomial.C.comp φ) (z + Polynomial.C ∘ r)
    A e tests ord h
  have hm : moved (mapFull Polynomial.C B) z =
      moved (mapFull (Polynomial.C.comp φ) A) (z + Polynomial.C ∘ r) := by
    unfold B
    rw [map_moved, map_full_comp, moved_compose]
  have hb := external_slice (mapFull Polynomial.C B) e j hj Polynomial.X
  rw [← map_observe, ← map_centerPart, positive_map] at hb
  rw [← hm, ← map_tests_comp] at hx
  rw [hb] at hx
  exact hx

end WSlope.Global

end

/-!
# The sparse evaluation oracle

The input consists of a test system, a center and the sparse state there.
A single polynomial path computes all coefficient slices at any prescribed
target. Correctness is proved for an arbitrary family of bounded individual
degree obeying the local test hypotheses. When there are at most s labels
the stored state is already the full coefficient box.
-/

noncomputable section

namespace WSlope.Global

open MvPolynomial

variable {P s d : Nat} {μ ι K : Type} [Fintype μ] [DecidableEq μ]
variable [Field K]

omit [DecidableEq μ] in
theorem inside_box (f : MvPolynomial μ K) (hd : ∀ i, degreeOf i f ≤ d) :
    Inside (box μ d) f := by
  intro m hm
  by_contra hn
  apply hm
  apply (box_range m).mpr
  intro i
  exact (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans (hd i)

theorem moved_coefficients (c r : μ → K) (F : Fin P → MvPolynomial μ K)
    (hd : ∀ b i, degreeOf i (F b) ≤ d) :
    moved (coefficients d c F) r = coefficients d (r+c) F := by
  funext b
  change translateVec (box μ d) r (unpack (box μ d) (WeightedCube.shift c (F b))) = _
  rw [translateVec, shift_vector, pack_unpack _ _
    (shift_inside _ box_downClosed c _ (inside_box (F b) (hd b))), WeightedCube.shift_add]
  rfl

omit [Fintype μ] [DecidableEq μ] in
theorem constant_shift (x : μ → K) (f : MvPolynomial μ K) :
    coeff 0 (WeightedCube.shift x f) = MvPolynomial.eval x f := by
  have he : MvPolynomial.constantCoeff.comp (WeightedCube.shift x) = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp [WeightedCube.shift]
  exact RingHom.congr_fun he f

omit [DecidableEq μ] in
theorem snapshot_zero (s d : Nat) (x : μ → K)
    (F : Fin P → MvPolynomial μ K) (b : Fin P) :
    snapshot s d x F b (zeroIndex s d μ) = MvPolynomial.eval x (F b) := by
  have he : box μ d 0 = 0 := Finsupp.ext fun i => box_apply _ i
  change coeff (box μ d 0) (WeightedCube.shift x (F b)) = _
  rw [he]
  exact constant_shift x (F b)

def completeAll (hs : Fintype.card μ ≤ s) (B : Sparse P s d μ K) : Full P d μ K :=
  fun b a => B b ⟨a, (Finset.card_le_univ (supp a)).trans hs⟩

def route (c x : μ → K) : μ → Polynomial K := fun j => displacement (x j) (c j)

omit [Fintype μ] [DecidableEq μ] in
theorem route_zero (c x : μ → K) : Polynomial.constantCoeff ∘ route c x = 0 := by
  funext i
  simp [route, displacement]

omit [Fintype μ] [DecidableEq μ] in
theorem route_one (c x : μ → K) : Polynomial.evalRingHom 1 ∘ route c x = x-c := by
  funext i
  change Polynomial.eval 1 (Polynomial.X * Polynomial.C (x i - c i)) = x i - c i
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, one_mul]

variable [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- Compute a new sparse state at x from an old state at c. The returned
state does not require the target to be another good point. -/
def relocate (sys : System s d ι K) (c : μ → K) (B : Sparse P s d μ K) (x : μ → K) :
    Sparse P s d μ K :=
  if hs : s < Fintype.card μ then
    mapSparse (Polynomial.evalRingHom 1) (sweep hs sys B (route c x))
  else
    observe s (moved (completeAll (Nat.le_of_not_lt hs) B) (x-c))

theorem relocate_observe (sys : System s d ι K) (c : μ → K) (A : Full P d μ K)
    (hr : s < Fintype.card μ → Ready sys A) (x : μ → K) :
    relocate sys c (observe s A) x = observe s (moved A (x-c)) := by
  unfold relocate
  split
  next hs =>
    rw [sweep_eq hs sys A (hr hs) _ (route_zero c x), map_observe,
      specialize_formal _ (fun z => Polynomial.eval_C) A, route_one]
  next => rfl

theorem relocate_eq (sys : System s d ι K) (c : μ → K)
    (F : Fin P → MvPolynomial μ K) (hd : ∀ b i, degreeOf i (F b) ≤ d)
    (hr : s < Fintype.card μ → Ready sys (coefficients d c F)) (x : μ → K) :
    relocate sys c (snapshot s d c F) x = snapshot s d x F := by
  unfold snapshot
  rw [relocate_observe sys c _ hr, moved_coefficients c _ F hd, sub_add_cancel]

/-- Evaluate one scalar coefficient at any target point. -/
def oracle (sys : System s d ι K) (c : μ → K) (B : Sparse P s d μ K)
    (x : μ → K) (b : Fin P) : K :=
  relocate sys c B x b (zeroIndex s d μ)

theorem oracle_eq (sys : System s d ι K) (c : μ → K)
    (F : Fin P → MvPolynomial μ K) (hd : ∀ b i, degreeOf i (F b) ≤ d)
    (hr : s < Fintype.card μ → Ready sys (coefficients d c F)) (x : μ → K) (b : Fin P) :
    oracle sys c (snapshot s d c F) x b = MvPolynomial.eval x (F b) := by
  rw [oracle, relocate_eq sys c F hd hr x, snapshot_zero]

end WSlope.Global

end
