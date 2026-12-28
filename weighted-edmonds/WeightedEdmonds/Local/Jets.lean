import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import WeightedEdmonds.Local.Univariate

section
/-!
# A finite pivot certificate for a possibly infinite family of equations

An arbitrary separating collection of scalar linear observations on a finite
coordinate set contains a separating square subcollection.  The proof adds
one coordinate at a time and uses elementary elimination on the old kernel.
-/

namespace WSlope

variable {σ K ρ : Type} [Field K] [DecidableEq σ]

def OnSet (S : Finset σ) (v : σ → K) := ∀ i, i ∉ S → v i = 0

def SeparatesSet (S : Finset σ) (L : ρ → (σ → K) → K) :=
  ∀ v, OnSet S v → (∀ r, L r v = 0) → ∀ i, v i = 0

theorem select_rows_aux (S : Finset σ) (L : ρ → (σ → K) → K)
    (hlin : ∀ r v w c, L r (fun j => v j - w j * c) = L r v - L r w * c)
    (h : SeparatesSet S L) :
    ∃ pivot : ∀ i, i ∈ S → ρ, ∀ v, OnSet S v →
      (∀ i hi, L (pivot i hi) v = 0) → ∀ i, v i = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨fun i hi => False.elim ((Finset.notMem_empty i) hi), ?_⟩
      intro v hv _ i
      exact hv i (Finset.notMem_empty i)
  | @insert x S hx ih =>
      have hS : SeparatesSet S L := by
        intro v hv
        apply h v
        intro i hi
        exact hv i (fun hm => hi (Finset.mem_insert_of_mem hm))
      obtain ⟨q, hq⟩ := ih hS
      let kernel := fun v : σ → K =>
        OnSet (insert x S) v ∧ ∀ i hi, L (q i hi) v = 0
      have kill : ∀ v, kernel v → v x = 0 → ∀ j, v j = 0 := by
        intro v hv hvx
        apply hq v _ hv.2
        intro i hi
        by_cases he : i = x
        · exact he ▸ hvx
        · exact hv.1 i (by simp [he,hi])
      have row : ∃ r, ∀ v, kernel v → L r v = 0 → ∀ i, v i = 0 := by
        by_cases hnon : ∃ v, kernel v ∧ v x ≠ 0
        · obtain ⟨u, hu, hux⟩ := hnon
          have he : ∃ r, L r u ≠ 0 := by
            by_contra hh
            apply hux
            exact h u hu.1 (fun r => by_contra fun e => hh ⟨r,e⟩) x
          obtain ⟨r, hr⟩ := he
          refine ⟨r, ?_⟩
          intro v hv hrv
          let c := v x / u x
          let w := fun j => v j - u j * c
          have hw : kernel w := by
            constructor
            · intro j hj
              simp [w, hv.1 j hj, hu.1 j hj]
            · intro i hi
              unfold w
              rw [hlin, hv.2 i hi, hu.2 i hi, zero_mul, sub_zero]
          have hwx : w x = 0 := by
            unfold w c
            rw [mul_div_cancel₀ _ hux, sub_self]
          have hwzero := kill w hw hwx
          have hwr : L r w = 0 := by
            have e : w = fun j => w j - w j * (1 : K) := by
              funext j
              simp [hwzero]
            calc
              L r w = L r (fun j => w j - w j * (1 : K)) := congrArg (L r) e
              _ = 0 := by rw [hlin, mul_one, sub_self]
          unfold w at hwr
          rw [hlin, hrv, zero_sub, neg_eq_zero] at hwr
          have hc := (mul_eq_zero.mp hwr).resolve_left hr
          intro i
          have e := hwzero i
          simpa [w, hc] using e
        · have hr : Nonempty ρ := by
            by_contra hn
            let v := fun i : σ => if i = x then (1 : K) else 0
            have hs : OnSet (insert x S) v := by
              intro i hi
              have he : i ≠ x := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
              exact if_neg he
            have hz := h v hs (fun r => False.elim (hn ⟨r⟩)) x
            simp [v] at hz
          obtain ⟨r⟩ := hr
          exact ⟨r, fun v hv _ => kill v hv (by_contra fun e => hnon ⟨v,hv,e⟩)⟩
      obtain ⟨r, hr⟩ := row
      let pivot : ∀ i, i ∈ insert x S → ρ := fun i hi =>
        if he : i = x then r else q i ((Finset.mem_insert.mp hi).resolve_left he)
      refine ⟨pivot, ?_⟩
      intro v hv hz
      apply hr v
      · refine ⟨hv, ?_⟩
        intro i hi
        have hix : i ≠ x := fun he => hx (he ▸ hi)
        simpa [pivot,hix] using hz i (Finset.mem_insert_of_mem hi)
      · simpa [pivot] using hz x (Finset.mem_insert_self x S)

theorem select_rows [Fintype σ] (L : ρ → (σ → K) → K)
    (hlin : ∀ r v w c, L r (fun j => v j - w j * c) = L r v - L r w * c)
    (h : ∀ v, (∀ r, L r v = 0) → ∀ i, v i = 0) :
    ∃ pivot : σ → ρ, ∀ v, (∀ i, L (pivot i) v = 0) → ∀ i, v i = 0 := by
  have hfull : SeparatesSet Finset.univ L := fun v _ => h v
  obtain ⟨p,hp⟩ := select_rows_aux Finset.univ L hlin hfull
  refine ⟨fun i => p i (Finset.mem_univ i), ?_⟩
  intro v hv
  exact hp v (fun i hi => False.elim (hi (Finset.mem_univ i))) (fun i _ => hv i)

end WSlope

end

/-!
# Correctness and uniqueness for recovery of a truncated displacement line

Inputs consist of the common constant slice, the initially prescribed rows,
the test polynomials and their normalization exponents. The caller provides
a solver on the omitted columns, or uses the abstract inverse.

The quotient polynomials witnessing the test bounds appear only in proofs.
Neither the decoder nor the schedule takes those polynomials as arguments.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ K ι : Type} [CommRing K]

theorem observation_jet (i : Pos P d) (slice : Slice P σ K)
    (B H : Table P d (σ → K)) (he : ∀ j, Earlier j i → B j = H j)
    (f : Test σ K) (e : Nat) (G : Plane σ K)
    (hn : atTable X externalVar slice H f = X ^ e * G) :
    FirstJet (deg i) (observation slice B i f e).coeff
      (origin G) (tangent (origin G) (delta B H i)) := by
  rw [observation_eq i slice B H he f e G hn]
  apply along_jet _ _ _ (deg_pos i)
  intro x
  have hseq : (translated (shift i B H) x).coeff =
      (fun n => (if n = 0 then MvPolynomial.X x else 0) +
        MvPolynomial.C (residue i B H n x)) := by
    funext n
    rw [translated, coeff_add, coeff_C, shift_coeff]
  rw [hseq]
  exact noise_jet MvPolynomial.C (map_zero _) MvPolynomial.X i B H he x

/-- The two measurements are the translated polynomial at external degree
zero, and the right-hand side at the degree of the current position. -/
def readLine (slice : Slice P σ K) (f : ι → Test σ K) (e : ι → Nat)
    (B : Table P d (σ → K)) (i : Pos P d) :
    (ι → Test σ K) × (ι → Test σ K) :=
  (fun r => (observation slice B i (f r) (e r)).coeff 0,
   fun r => (observation slice B i (f r) (e r)).coeff (deg i))

def Bounds (slice : Slice P σ K) (H : Table P d (σ → K))
    (f : ι → Test σ K) (e : ι → Nat) (G : ι → Plane σ K) : Prop :=
  ∀ r, atTable X externalVar slice H (f r) = X ^ e r * G r

def reducedTests (G : ι → Plane σ K) (r : ι) : Test σ K := origin (G r)

theorem readLine_eq (i : Pos P d) (slice : Slice P σ K)
    (B H : Table P d (σ → K)) (he : ∀ j, Earlier j i → B j = H j)
    (f : ι → Test σ K) (e : ι → Nat) (G : ι → Plane σ K)
    (hn : Bounds slice H f e G) :
    readLine slice f e B i =
      (reducedTests G, response (reducedTests G) (delta B H i)) := by
  apply Prod.ext
  · funext r
    exact (observation_jet i slice B H he (f r) (e r) (G r) (hn r)).constant
  · funext r
    exact (observation_jet i slice B H he (f r) (e r) (G r) (hn r)).leading

/-- The solver is only used on consistent systems arising on the true line.
Any particular linear-algebra implementation with the specified left-inverse
property suffices. The initial unknown rows are arbitrary. -/
theorem reconstruct_line_with_solver (slice : Slice P σ K)
    (H B : Table P d (σ → K)) (known : σ → Prop)
    (f : ι → Test σ K) (e : ι → Nat) (G : ι → Plane σ K)
    (hn : Bounds slice H f e G) (hb : Agrees known B H)
    (solve : (ι → Test σ K) → (ι → Test σ K) → σ → K)
    (hs : ∀ v, Supported known v →
      solve (reducedTests G) (response (reducedTests G) v) = v) :
    run (corrected (readLine slice f e) solve) B = H := by
  apply reconstruct_of_leftInverse H known response (reducedTests G)
      (readLine slice f e) solve hs _ B hb
  intro T i _ he
  exact readLine_eq i slice T H he f e G hn

end WSlope

end

/-!
# What is readable from the constant slice

The center calculation determines the reduced test, and the order whenever
the reduced test is nonzero. Consequently uniqueness needs only the good
condition on one line. The alternative line need only obey the same bounds.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ K ι : Type} [CommRing K]

/-- Set the external variable to zero while retaining the precision
variable and the full independent noise. -/
def centerMap : Plane σ K →+* Curve σ K :=
  Polynomial.mapRingHom Polynomial.constantCoeff

def centerInput (slice : Slice P σ K) (x : σ) : Curve σ K :=
  (∑ b, C (MvPolynomial.C (slice b x)) * X ^ b.val) +
    X ^ P * C (MvPolynomial.X x)

def atCenter (slice : Slice P σ K) (f : Test σ K) : Curve σ K :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (centerInput slice) f

@[simp] theorem center_scalar (r : K) :
    centerMap (scalar r : Plane σ K) = C (MvPolynomial.C r) := by
  change (C (C (MvPolynomial.C r)) : Plane σ K).map constantCoeff = _
  rw [Polynomial.map_C, constantCoeff_apply, coeff_C_zero]

@[simp] theorem center_noise (x : σ) :
    centerMap (noise x : Plane σ K) = C (MvPolynomial.X x) := by
  change (C (C (MvPolynomial.X x)) : Plane σ K).map constantCoeff = _
  rw [Polynomial.map_C, constantCoeff_apply, coeff_C_zero]

@[simp] theorem center_external :
    centerMap (externalVar : Plane σ K) = 0 := by
  change (C X : Plane σ K).map constantCoeff = _
  rw [Polynomial.map_C, constantCoeff_apply, coeff_X_zero, map_zero]

@[simp] theorem center_X : centerMap (X : Plane σ K) = X :=
  Polynomial.map_X _

theorem center_table (slice : Slice P σ K) (H : Table P d (σ → K))
    (f : Test σ K) :
    centerMap (atTable X externalVar slice H f) = atCenter slice f := by
  unfold atTable atCenter
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · exact RingHom.ext center_scalar
  · funext x
    simp only [centerInput, body, map_add, map_mul, map_pow, map_sum,
      center_scalar, center_noise, center_external, center_X]
    have hz : ∀ j : Pos P d, (0 : Curve σ K) ^ deg j = 0 :=
      fun j => zero_pow (Nat.ne_of_gt (deg_pos j))
    simp [hz]

theorem center_factor (slice : Slice P σ K) (H : Table P d (σ → K))
    (f : Test σ K) (e : Nat) (G : Plane σ K)
    (h : atTable X externalVar slice H f = X ^ e * G) :
    atCenter slice f = X ^ e * centerMap G := by
  rw [← center_table slice H, h, map_mul, map_pow, center_X]

theorem center_reduced (slice : Slice P σ K) (H : Table P d (σ → K))
    (f : Test σ K) (e : Nat) (G : Plane σ K)
    (h : atTable X externalVar slice H f = X ^ e * G) :
    (atCenter slice f).coeff e = origin G := by
  rw [center_factor slice H f e G h, coeff_X_pow_mul', if_pos (Nat.le_refl _), Nat.sub_self]
  change (G.map constantCoeff).coeff 0 = _
  rw [Polynomial.coeff_map]
  rfl

end WSlope

end

/-!
# Translation of the noise when an arbitrary tail is dropped

The exact determinant path may contain terms of arbitrarily high precision
order. The path given to reconstruction is its finite table. Their difference
is an arbitrary polynomial in the two scalar variables times the precision
power. This module proves that truncation preserves the required lower bounds
and the injective response. The argument uses no hypotheses on the higher
coefficients and no characteristic restriction.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ K ι : Type} [CommRing K]

/-- Translation of all the noise variables by a constant vector. -/
def move (c : σ → K) : Test σ K →+* Test σ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun x => MvPolynomial.X x + MvPolynomial.C (c x))

@[simp] theorem move_C (c : σ → K) (a : K) :
    move c (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem move_X (c : σ → K) (x : σ) :
    move c (MvPolynomial.X x) = MvPolynomial.X x + MvPolynomial.C (c x) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem undo_move (c : σ → K) (g : Test σ K) :
    move (fun x => -c x) (move c g) = g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f x hf =>
      rw [map_mul, map_mul, hf, move_X, map_add, move_X, move_C, map_neg,
        add_assoc, neg_add_cancel, add_zero]

theorem tangent_move (c : σ → K) (g : Test σ K) (v : σ → K) :
    tangent (move c g) v = move c (tangent g v) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => rw [map_add, tangent_add, hf, hg, tangent_add, map_add]
  | mul_X f x hf =>
      rw [map_mul, tangent_mul, hf, tangent_mul, map_add, map_mul, map_mul,
        move_X, tangent_add, tangent_X, tangent_C, move_C, add_zero]

theorem good_move (known : σ → Prop) (c : σ → K) (g : ι → Test σ K)
    (hg : Good known g) : Good known (fun r => move c (g r)) := by
  intro v hv hz
  apply hg v hv
  intro r
  have h : tangent (move c (g r)) v = 0 := hz r
  rw [tangent_move] at h
  have e := congrArg (move (fun x => -c x)) h
  rw [undo_move, map_zero] at e
  exact e

abbrev Tail (K : Type) [CommRing K] := Polynomial (Polynomial K)

def liftTail : Tail K →+* Plane σ K :=
  Polynomial.mapRingHom (Polynomial.mapRingHom MvPolynomial.C)

def tailOrigin (p : Tail K) := (p.coeff 0).coeff 0

def originMap : Plane σ K →+* Test σ K := constantCoeff.comp constantCoeff

def dropTail (D : σ → Tail K) : Plane σ K →+* Plane σ K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom scalar (fun x => noise x - liftTail (D x)))
      externalVar)
    X

@[simp] theorem drop_scalar (D : σ → Tail K) (a : K) :
    dropTail D (scalar a) = scalar a := by
  simp [dropTail, scalar]

@[simp] theorem drop_noise (D : σ → Tail K) (x : σ) :
    dropTail D (noise x) = noise x - liftTail (D x) := by
  simp [dropTail, noise]

@[simp] theorem drop_external (D : σ → Tail K) :
    dropTail D externalVar = externalVar := by
  simp [dropTail, externalVar]

@[simp] theorem drop_X (D : σ → Tail K) :
    dropTail D X = X := by
  simp [dropTail]

@[simp] theorem tail_C_C (a : K) :
    (liftTail (C (C a)) : Plane σ K) = scalar a := by
  simp [liftTail, scalar]

@[simp] theorem tail_C_X :
    (liftTail (C X) : Plane σ K) = externalVar := by
  simp [liftTail, externalVar]

@[simp] theorem tail_X :
    (liftTail X : Plane σ K) = X := by
  simp [liftTail]

@[simp] theorem drop_liftTail (D : σ → Tail K) (p : Tail K) :
    dropTail D (liftTail p) = liftTail p := by
  have he : (dropTail D).comp liftTail = liftTail := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, tail_C_C, drop_scalar]
      · simp only [RingHom.comp_apply, tail_C_X, drop_external]
    · simp only [RingHom.comp_apply, tail_X, drop_X]
  exact RingHom.congr_fun he p

@[simp] theorem origin_scalar (a : K) :
    originMap (scalar a : Plane σ K) = MvPolynomial.C a := by
  simp [originMap, scalar]

@[simp] theorem origin_noise (x : σ) :
    originMap (noise x : Plane σ K) = MvPolynomial.X x := by
  simp [originMap, noise]

@[simp] theorem origin_external :
    originMap (externalVar : Plane σ K) = 0 := by
  simp [originMap, externalVar]

@[simp] theorem origin_X :
    originMap (X : Plane σ K) = 0 := by
  simp [originMap]

@[simp] theorem origin_tail (p : Tail K) :
    originMap (liftTail p : Plane σ K) = MvPolynomial.C (tailOrigin p) := by
  simp [originMap, liftTail, tailOrigin]

theorem origin_drop (D : σ → Tail K) (G : Plane σ K) :
    origin (dropTail D G) = move (fun x => -tailOrigin (D x)) (origin G) := by
  have he : originMap.comp (dropTail D) =
      (move (fun x => -tailOrigin (D x))).comp originMap := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext
        · intro a
          change originMap (dropTail D (scalar a)) = move _ (originMap (scalar a))
          rw [drop_scalar, origin_scalar, move_C]
        · intro x
          change originMap (dropTail D (noise x)) = move _ (originMap (noise x))
          have hs : originMap (noise x - liftTail (D x) : Plane σ K) =
              originMap (noise x) - originMap (liftTail (D x)) :=
            map_sub (originMap (σ := σ) (K := K)) (noise x) (liftTail (D x))
          rw [drop_noise, hs, origin_noise, origin_tail, move_X, map_neg, sub_eq_add_neg]
      · change originMap (dropTail D externalVar) = move _ (originMap externalVar)
        rw [drop_external, origin_external, map_zero]
    · change originMap (dropTail D X) = move _ (originMap X)
      rw [drop_X, origin_X, map_zero]
  exact RingHom.congr_fun he G

/-- Evaluate a raw test on the true path including its arbitrary tail. -/
def exactTable (slice : Slice P σ K) (H : Table P d (σ → K)) (D : σ → Tail K)
    (f : Test σ K) : Plane σ K :=
  MvPolynomial.eval₂Hom scalar
    (fun x => body X externalVar slice H x + X ^ P * liftTail (D x) + X ^ P * noise x) f

theorem drop_exactTable (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : Test σ K) :
    dropTail D (exactTable slice H D f) = atTable X externalVar slice H f := by
  unfold exactTable atTable
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · exact RingHom.ext (drop_scalar D)
  · funext x
    simp only [body, map_sum, map_mul, map_add, map_pow, drop_scalar,
      drop_X, drop_external, drop_liftTail, drop_noise]
    ring

theorem transfer_bounds (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : ι → Test σ K) (e : ι → Nat) (G : ι → Plane σ K)
    (h : ∀ r, exactTable slice H D (f r) = X ^ e r * G r) :
    Bounds slice H f e (fun r => dropTail D (G r)) := by
  intro r
  have ht := congrArg (dropTail D) (h r)
  rw [drop_exactTable, map_mul, map_pow, drop_X] at ht
  exact ht

/-- Convert the raw lower-order coefficient tests directly to normalized
quotients on the exact path. -/
theorem factor_tests (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : ι → Test σ K) (e : ι → Nat)
    (h : ∀ r k, k < e r → (exactTable slice H D (f r)).coeff k = 0) :
    ∃ G : ι → Plane σ K, ∀ r, exactTable slice H D (f r) = X ^ e r * G r := by
  have he : ∀ r, ∃ g, exactTable slice H D (f r) = X ^ e r * g :=
    fun r => Polynomial.X_pow_dvd_iff.mpr (h r)
  exact ⟨fun r => Classical.choose (he r), fun r => Classical.choose_spec (he r)⟩

end WSlope

end

/-!
# Coordinates on the unknown rows

Extension by zero identifies the subspace of possible errors with ordinary
vectors indexed by the omitted coordinates.
-/

noncomputable section

namespace WSlope

variable {σ K : Type} [CommRing K]

abbrev Missing (known : σ → Prop) := {x : σ // ¬known x}

variable (known : σ → Prop) [DecidablePred known]

def fromMissing (v : Missing known → K) (x : σ) : K :=
  if h : known x then 0 else v ⟨x,h⟩

def toMissing (v : σ → K) (j : Missing known) := v j.val

theorem from_to_missing (v : σ → K) (hv : Supported known v) :
    fromMissing known (toMissing known v) = v := by
  funext x
  unfold fromMissing
  by_cases h : known x
  · rw [dif_pos h]
    exact (hv x h).symm
  · rw [dif_neg h]
    rfl

end WSlope

end

/-!
# Recovering the common normalization orders by finite search

Several test rows may be coefficients in the internal translation variables
of one polynomial.  The common order is the minimum over those rows, and a
single row achieving the order suffices.  The raw instance is described
before truncation.  The search reads just the given constant slice.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ K ι : Type} [CommRing K]

def exactReduced (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : ι → Test σ K) (e : ι → Nat) (r : ι) : Test σ K :=
  ((exactTable slice H D (f r)).coeff (e r)).coeff 0

def knownReduced (slice : Slice P σ K) (f : ι → Test σ K)
    (e : ι → Nat) (r : ι) : Test σ K :=
  (atCenter slice (f r)).coeff (e r)

/-- A group can be the list of internal monomial indices for one relation.
No assumption of pairwise disjointness is needed. -/
structure Guards (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : ι → Test σ K) (e : ι → Nat)
    (peers : ι → List ι) (bound : Nat) : Prop where
  lower : ∀ r k, k < e r → (exactTable slice H D (f r)).coeff k = 0
  bounded : ∀ r, e r ≤ bound
  common : ∀ r j, j ∈ peers r → e j = e r
  attained : ∀ r, ∃ j ∈ peers r, exactReduced slice H D f e j ≠ 0

theorem knownReduced_eq {slice : Slice P σ K} {H : Table P d (σ → K)}
    {f : ι → Test σ K} {e : ι → Nat} {G : ι → Plane σ K}
    (hn : Bounds slice H f e G) :
    knownReduced slice f e = reducedTests G :=
  funext fun r => center_reduced slice H (f r) (e r) (G r) (hn r)

theorem exactReduced_eq {slice : Slice P σ K} {H : Table P d (σ → K)}
    {D : σ → Tail K} {f : ι → Test σ K} {e : ι → Nat}
    {G : ι → Plane σ K} (hn : ∀ r, exactTable slice H D (f r) = X ^ e r * G r) :
    exactReduced slice H D f e = reducedTests G := by
  funext r
  unfold exactReduced
  rw [hn r, coeff_X_pow_mul', if_pos (Nat.le_refl _), Nat.sub_self]
  rfl

theorem knownReduced_move {slice : Slice P σ K} {H : Table P d (σ → K)}
    {D : σ → Tail K} {f : ι → Test σ K} {e : ι → Nat}
    (h : ∀ r k, k < e r → (exactTable slice H D (f r)).coeff k = 0) :
    knownReduced slice f e =
      fun r => move (fun x => -tailOrigin (D x)) (exactReduced slice H D f e r) := by
  obtain ⟨G, hn⟩ := factor_tests slice H D f e h
  rw [knownReduced_eq (transfer_bounds slice H D f e G hn), exactReduced_eq hn]
  exact funext fun r => origin_drop D (G r)

theorem knownReduced_good {slice : Slice P σ K} {H : Table P d (σ → K)}
    {D : σ → Tail K} {f : ι → Test σ K} {e : ι → Nat}
    {known : σ → Prop}
    (h : ∀ r k, k < e r → (exactTable slice H D (f r)).coeff k = 0)
    (hg : Good known (exactReduced slice H D f e)) :
    Good known (knownReduced slice f e) := by
  rw [knownReduced_move h]
  exact good_move _ _ _ hg

theorem first_true {p : Nat → Bool} {b e : Nat}
    (he : e ≤ b) (hp : p e = true) (hl : ∀ j, j < e → p j ≠ true) :
    (List.range (b+1)).find? p = some e := by
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨hp, List.range e, (List.range (b-e)).map (fun j => e+1+j), ?_, ?_⟩
  · have ht : b+1 = (e+1)+(b-e) := by omega
    rw [ht, List.range_add, List.range_succ]
    simp
  · intro j hj
    simpa using hl j (List.mem_range.mp hj)

variable [DecidableEq σ] [DecidableEq K]

def occupied (slice : Slice P σ K) (f : ι → Test σ K) (peers : ι → List ι)
    (r : ι) (k : Nat) : Bool :=
  (peers r).any fun j => decide ((atCenter slice (f j)).coeff k ≠ 0)

/-- Search every possible order up to the known bound. The fallback value
is outside the searched range and is never used under the guards. -/
def readOrder (slice : Slice P σ K) (f : ι → Test σ K)
    (peers : ι → List ι) (bound : Nat) (r : ι) : Nat :=
  ((List.range (bound+1)).find? (occupied slice f peers r)).getD (bound+1)

theorem readOrder_eq {slice : Slice P σ K} {H : Table P d (σ → K)}
    {D : σ → Tail K} {f : ι → Test σ K} {e : ι → Nat}
    {peers : ι → List ι} {bound : Nat}
    (h : Guards slice H D f e peers bound) :
    readOrder slice f peers bound = e := by
  obtain ⟨G, hn⟩ := factor_tests slice H D f e h.lower
  have ht := transfer_bounds slice H D f e G hn
  funext r
  have ho : occupied slice f peers r (e r) = true := by
    obtain ⟨j, hj, hne⟩ := h.attained r
    apply List.any_eq_true.mpr
    refine ⟨j, hj, decide_eq_true ?_⟩
    rw [← h.common r j hj]
    change knownReduced slice f e j ≠ 0
    rw [knownReduced_move h.lower]
    intro hz
    have hh := congrArg (move (fun x => -(-tailOrigin (D x)))) hz
    rw [undo_move (fun x => -tailOrigin (D x)), map_zero] at hh
    exact hne hh
  have hl : ∀ k, k < e r → occupied slice f peers r k ≠ true := by
    intro k hk hz
    obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp hz
    apply of_decide_eq_true hj'
    have hk' : k < e j := by rw [h.common r j hj]; exact hk
    rw [center_factor slice H _ _ _ (ht j), coeff_X_pow_mul', if_neg (Nat.not_le_of_lt hk')]
  unfold readOrder
  rw [first_true (h.bounded r) ho hl]
  rfl

end WSlope

end

/-!
# Finite coefficient rows

Enumerate precisely the rows visible in a tangent polynomial on an omitted
coordinate. A row consists of a test index and a noise monomial. The set of
possible tuples of rows is finite even when the coefficient field is infinite.
This deliberately simple search is used with bounded local dimension.
-/

noncomputable section

namespace WSlope

variable {σ K ι : Type} [CommRing K] [Fintype σ] [DecidableEq σ]
variable [Fintype ι] [DecidableEq ι] (known : σ → Prop) [DecidablePred known]

abbrev RowChoice (ι : Type) := Missing known → ι × (σ →₀ Nat)

def rowIds (pick : RowChoice known ι) (r : Missing known) := (pick r).1

def rowMonomials (pick : RowChoice known ι) (r : Missing known) := (pick r).2

def visibleRows (g : ι → Test σ K) : Finset (ι × (σ →₀ Nat)) :=
  Finset.univ.biUnion fun r =>
    Finset.univ.biUnion fun j : Missing known =>
      (tangent (g r) (unitVec K j.val)).support.image (Prod.mk r)

theorem visibleRows_iff (g : ι → Test σ K) (r : ι) (m : σ →₀ Nat) :
    (r,m) ∈ visibleRows known g ↔
      ∃ j : Missing known, m ∈ (tangent (g r) (unitVec K j.val)).support := by
  simp [visibleRows]

/-- Enumeration order is immaterial. -/
def candidates (g : ι → Test σ K) : List (RowChoice known ι) :=
  (Finset.univ : Finset (Missing known → {u // u ∈ visibleRows known g})).toList.map
    fun c j => (c j).val

theorem candidates_iff (g : ι → Test σ K) (pick : RowChoice known ι) :
    pick ∈ candidates known g ↔
      ∀ r, ∃ j : Missing known,
        rowMonomials known pick r ∈
          (tangent (g (rowIds known pick r)) (unitVec K j.val)).support := by
  constructor
  · intro h r
    obtain ⟨c, _, he⟩ := List.mem_map.mp h
    rw [← he]
    exact (visibleRows_iff known g _ _).mp (c r).property
  · intro h
    let c : Missing known → {u // u ∈ visibleRows known g} :=
      fun r => ⟨pick r, (visibleRows_iff known g _ _).mpr (h r)⟩
    exact List.mem_map.mpr ⟨c, by simp, rfl⟩

/-- A decidable condition on rows can be searched without asking for a
selected coefficient minor as an input. -/
theorem search_success (g : ι → Test σ K) (cond : RowChoice known ι → Bool)
    (pick : RowChoice known ι) (hp : pick ∈ candidates known g)
    (hc : cond pick = true) :
    ∃ c, (candidates known g).find? cond = some c ∧ cond c = true := by
  cases he : (candidates known g).find? cond with
  | none => exact False.elim (List.find?_eq_none.mp he pick hp hc)
  | some c => exact ⟨c,rfl,List.find?_some he⟩

end WSlope

end

/-!
# Coefficient specialization and exact univariate division

A numerical certificate at a given point is also useful over a polynomial
path through that point. All coefficients of the test rows and their
tangent entries specialize by ring homomorphisms. Exact division in the
path parameter needs only division by a monic polynomial and scaling.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P : Nat} {σ K L ι : Type} [CommRing K] [CommRing L]

def mapSlice (h : K →+* L) (slice : Slice P σ K) : Slice P σ L :=
  fun b x => h (slice b x)

def mapTests (h : K →+* L) (g : ι → Test σ K) : ι → Test σ L :=
  fun r => MvPolynomial.map h (g r)

theorem map_along (h : K →+* L) (y : σ → Curve σ K) (g : Test σ K) :
    (along y g).map (MvPolynomial.map h) =
      along (fun x => (y x).map (MvPolynomial.map h)) (MvPolynomial.map h g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => rw [map_add, Polynomial.map_add, hf, hg, map_add, map_add]
  | mul_X f x hf =>
      rw [map_mul, Polynomial.map_mul, hf, along_X, map_mul, MvPolynomial.map_X, map_mul, along_X]

theorem map_tangent (h : K →+* L) (g : Test σ K) (v : σ → K) :
    MvPolynomial.map h (tangent g v) =
      tangent (MvPolynomial.map h g) (fun x => h (v x)) := by
  have he : (fun x => (affine v x).map (MvPolynomial.map h)) =
      affine (fun x => h (v x)) := by
    funext x
    simp [affine]
  unfold tangent
  rw [← Polynomial.coeff_map, map_along, he]

theorem map_entry [DecidableEq σ] (h : K →+* L)
    (g : ι → Test σ K) (a : ι) (m : σ →₀ Nat) (x : σ) :
    h (entry g a m x) = entry (mapTests h g) a m x := by
  have he : (fun j => h (unitVec K x j)) = unitVec L x := by
    funext j
    simp [unitVec, apply_ite h]
  unfold entry mapTests
  rw [← MvPolynomial.coeff_map, map_tangent, he]

theorem map_centerInput (h : K →+* L) (slice : Slice P σ K) :
    (fun x => (centerInput slice x).map (MvPolynomial.map h)) =
      centerInput (mapSlice h slice) := by
  funext x
  simp [centerInput, mapSlice, Polynomial.map_sum]

theorem map_center (h : K →+* L) (slice : Slice P σ K) (f : Test σ K) :
    (atCenter slice f).map (MvPolynomial.map h) =
      atCenter (mapSlice h slice) (MvPolynomial.map h f) := by
  change (along (centerInput slice) f).map (MvPolynomial.map h) =
    along (centerInput (mapSlice h slice)) (MvPolynomial.map h f)
  rw [map_along, map_centerInput]

theorem map_knownReduced (h : K →+* L) (slice : Slice P σ K)
    (f : ι → Test σ K) (e : ι → Nat) :
    mapTests h (knownReduced slice f e) =
      knownReduced (mapSlice h slice) (mapTests h f) e := by
  funext r
  unfold mapTests knownReduced
  rw [← Polynomial.coeff_map, map_center]

section Division

variable {F : Type} [Field F]

/-- Univariate division by scaling both inputs to make the denominator monic.
Only the exact, nonzero-denominator case is used in reconstruction. -/
def exactQuot (n q : Polynomial F) : Polynomial F :=
  (n * C (leadingCoeff q)⁻¹) /ₘ (q * C (leadingCoeff q)⁻¹)

theorem exactQuot_mul (p q : Polynomial F) (hq : q ≠ 0) :
    exactQuot (q * p) q = p := by
  unfold exactQuot
  rw [mul_right_comm q p, Polynomial.mul_divByMonic_cancel_left p
    (Polynomial.monic_mul_leadingCoeff_inv hq)]

end Division

end WSlope

end

/-!
# The finite linear systems and their specialization

The response of a supported error is exactly matrix multiplication by the
selected coefficient rows. Every entry specializes along coefficient maps.
-/

noncomputable section

namespace WSlope

open scoped Matrix

variable {σ K ι : Type} [CommRing K] [Fintype σ] [DecidableEq σ]

variable (known : σ → Prop) [DecidablePred known]
    (row : Missing known → ι) (expo : Missing known → σ →₀ Nat)

/-- The selected coefficient rows on the unknown columns. -/
def systemMatrix (g : ι → Test σ K) : Matrix (Missing known) (Missing known) K :=
  fun r j => entry g (row r) (expo r) j.val

def selectRhs (rhs : ι → Test σ K) (r : Missing known) : K :=
  MvPolynomial.coeff (expo r) (rhs (row r))

theorem selected_response (g : ι → Test σ K) (v : σ → K) (hv : Supported known v) :
    selectRhs known row expo (response g v) =
      systemMatrix known row expo g *ᵥ toMissing known v := by
  funext r
  unfold selectRhs
  rw [response_coeff, ← Fintype.sum_subtype_add_sum_subtype known]
  have hz : (∑ x : {x // known x}, v x * entry g (row r) (expo r) x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [hv x x.property, zero_mul]
  rw [hz, zero_add]
  change _ = ∑ j : Missing known, entry g (row r) (expo r) j * v j
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem map_systemMatrix {L : Type} [CommRing L] (h : K →+* L)
    (g : ι → Test σ K) :
    h.mapMatrix (systemMatrix known row expo g) =
      systemMatrix known row expo (mapTests h g) := by
  ext r j
  exact map_entry h g (row r) (expo r) j.val

end WSlope

end
