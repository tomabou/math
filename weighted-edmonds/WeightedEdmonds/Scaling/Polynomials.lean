import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import WeightedEdmonds.Scaling.Support

section
/-
A bound on the actual number of doubling rounds including tie-breaking and
the auxiliary barrier. The number of auxiliary variables does not occur in
this round bound, because the radix encoding precedes the auxiliary extension.
-/

namespace WScaling

variable {n m : Nat} {B : Int} {W : Nat} {w : Weight n}

theorem norm_le (w : Weight n) (h : ∀ i, (w i).natAbs ≤ W) : norm w ≤ W := by
  unfold norm
  generalize List.finRange n = is
  induction is with
  | nil => simp [maxAt]
  | cons i is ih => rw [maxAt]; exact Nat.max_le.mpr ⟨h i, ih⟩

end WScaling

end

section
/-
An explicit straight-line schedule of state operations. One entry stands
for a doubling, a single-coordinate correction, or a precision trim. This
counts abstract steps, not the work of the small-support implementation.
-/

namespace WScaling

variable {n : Nat} {K : Type}

inductive Op (n : Nat) where
  | twice
  | digit (i : Fin n) (e : Int)
  | cut

def applyOp (d : Int) (s : State n K) : Op n → State n K
  | .twice => double s
  | .digit i e => step d i e s
  | .cut => trim (budget n d) s

def digitOps (w : Weight n) : List (Op n) :=
  (List.finRange n).map (fun i => .digit i (digit (w i)))

end WScaling

end

section
/-
The bridge between the core binary-scaling model and actual mathlib
multivariate polynomials. Equal monomials are collected by MvPolynomial.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m d N : ℕ} {K : Type} [CommRing K]

abbrev Poly (n : ℕ) (K : Type) [CommRing K] := MvPolynomial (Fin n) K
abbrev Mon (n : ℕ) := Fin n →₀ ℕ

noncomputable def terms (P : Poly n K) : Support n K :=
  P.support.toList.map (fun a : Mon n => ⟨a, coeff a P⟩)

theorem terms_mem {P : Poly n K} {x : Term n K} :
    x ∈ terms P ↔ ∃ a ∈ P.support, x = ⟨a, coeff a P⟩ := by
  simp only [terms, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem terms_reduced (P : Poly n K) : Reduced (terms P) := by
  constructor
  · rw [terms, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp P.support.nodup_toList).imp
    intro a b h h'
    exact h (Finsupp.ext (fun i => congrFun h' i))
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := terms_mem.mp hx
    exact mem_support_iff.mp ha

theorem terms_nil (P : Poly n K) : terms P = [] ↔ P = 0 := by
  simp [terms, MvPolynomial.eq_zero_iff]

theorem terms_bounded {P : Poly n K} (hp : ∀ i, degreeOf i P ≤ d) :
    Bounded (terms P) (d : ℤ) := by
  intro x hx i
  obtain ⟨a, ha, rfl⟩ := terms_mem.mp hx
  exact Int.ofNat_le.mpr ((monomial_le_degreeOf i ha).trans (hp i))

theorem dot_sum (w : Weight n) (x : Power n) :
    dot w x = ∑ i, w i * (x i : ℤ) := by
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (unique_coords n)]
  unfold dot
  generalize List.finRange n = is
  induction is with
  | nil => rfl
  | cons i is ih => simp only [dotAt, ih, List.map_cons, List.sum_cons]

theorem mass_sum (x : Power n) : mass x = ∑ i, (x i : ℤ) := by
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (unique_coords n)]
  unfold mass
  generalize List.finRange n = is
  induction is with
  | nil => rfl
  | cons i is ih => simp only [massAt, ih, List.map_cons, List.sum_cons]

theorem terms_total {P : Poly n K} (hp : P.totalDegree ≤ N) :
    TotalBound (terms P) (N : ℤ) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := terms_mem.mp hx
  have h := (le_totalDegree ha).trans hp
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  rw [mass_sum]
  simpa using (Int.ofNat_le.mpr h)

def Attains (P : Poly n K) (w : Weight n) (r : Witness n K) : Prop :=
  (∃ a : Mon n, r.winner.key = a ∧ r.winner.coeff = coeff a P ∧ coeff a P ≠ 0 ∧
    (∑ i, w i * (a i : ℤ)) = r.degree) ∧
  (∀ a : Mon n, coeff a P ≠ 0 → (∑ i, w i * (a i : ℤ)) ≤ r.degree)

theorem attains_of_optimal {P : Poly n K} {w : Weight n} {r : Witness n K}
    (h : Optimal (terms P) w r) : Attains P w r := by
  obtain ⟨hm, _, hv, hbest⟩ := h
  obtain ⟨a, ha, hterm⟩ := terms_mem.mp hm
  rw [hterm, dot_sum] at hv
  constructor
  · exact ⟨a, congrArg Term.key hterm, congrArg Term.coeff hterm, mem_support_iff.mp ha, hv⟩
  · intro b hb
    have hx := hbest _ (terms_mem.mpr ⟨b, mem_support_iff.mpr hb, rfl⟩)
    rw [dot_sum] at hx
    exact hx

end WScaling.Polynomial

end

section
/-
Operational specification at every command boundary, including the
weight vector, validity of the current rows, and precision side conditions.
This module requires only Lean core.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d : Int} {f : Support n K}
variable {s t v : State n K} {u w y : Weight n}

def afterOp (u : Weight n) : Op n → Weight n
  | .twice => fun i => 2 * u i
  | .digit i e => change u i e
  | .cut => u

def Legal (d : Int) (s : State n K) : Op n → Prop
  | .twice => s.prec = budget n d
  | .digit _ e =>
      -1 ≤ e ∧ e ≤ 1 ∧ d < s.prec ∧ budget n d < s.prec ∧ s.prec ≤ 2 * budget n d
  | .cut => budget n d ≤ s.prec ∧ s.prec ≤ 2 * budget n d

/-- A proof-level trajectory. The implementation need not store one. -/
inductive Passage (f : Support n K) (d : Int) :
    Weight n → State n K → List (Op n) → Weight n → State n K → Prop where
  | nil (u s) : Valid f u s → Passage f d u s [] u s
  | cons (u s op) {ops w t} :
      Valid f u s → Legal d s op →
      Passage f d (afterOp u op) (applyOp d s op) ops w t →
      Passage f d u s (op :: ops) w t

theorem Passage.append {ops more : List (Op n)}
    (h : Passage f d u s ops w t) (g : Passage f d w t more y v) :
    Passage f d u s (ops ++ more) y v := by
  induction h with
  | nil => exact g
  | cons _ _ _ hs ho _ ih =>
    rw [List.cons_append]
    exact .cons _ _ _ hs ho (ih g)

theorem digit_passage (w : Weight n) (is : List (Fin n)) (hb : Bounded f d)
    (hs : Valid f u s)
    (hp : Safe d (fun i => digit (w i)) (budget n d+1) (2*budget n d) is s) :
    Passage f d u s (is.map (fun i => Op.digit i (digit (w i))))
      (sweepWeights (fun i => digit (w i)) is u) (sweep d (fun i => digit (w i)) is s) := by
  induction is generalizing u s with
  | nil => exact .nil _ _ hs
  | cons i is ih =>
    obtain ⟨hd,hl,hh,hp'⟩ := hp
    obtain ⟨he,he'⟩ := digit_bounds (w i)
    apply Passage.cons u s _ hs
    · exact ⟨he,he',hd,by omega,hh⟩
    · exact ih (step_valid i hs hb (digit_bounds (w i)) hd) hp'

theorem round_passage (w : Weight n) (hd : 0 ≤ d) (hb : Bounded f d)
    (hs : Valid f u s) (hp : s.prec = budget n d) :
    Passage f d u s ([.twice] ++ digitOps w ++ [.cut])
      (fun i => 2 * u i + digit (w i)) (roundStep d (fun i => digit (w i)) s) := by
  let a := fun i => digit (w i)
  let l := List.finRange n
  have hx : budget n d + 1 + (l.length : Int) * d ≤ (double s).prec := by
    simp only [l, List.length_finRange, double, hp, budget]
    omega
  have hN := budget_pos n hd
  obtain ⟨hv, hlo, hhi, safe⟩ := sweep_valid a l (hi := 2 * budget n d)
    hd hb (fun i => digit_bounds (w i)) (by omega) (double_valid hs) hx (by simp [double,hp])
  have he : sweepWeights a l (fun i => 2*u i) = (fun i => 2*u i + digit (w i)) := by
    funext i
    rw [sweepWeights_eq a _ (unique_coords n)]
    simp [a]
  have ht : budget n d ≤ (sweep d a l (double s)).prec := by omega
  rw [← he]
  apply Passage.cons u s Op.twice hs hp
  apply (digit_passage w l hb (double_valid hs) safe).append
  exact .cons _ _ .cut hv ⟨ht,hhi⟩ (.nil _ _ (trim_valid hv ht))

end WScaling

end

section
/-
The extra-label projection is the actual polynomial substitution with
auxiliary variables set to zero. It preserves coefficients of every ordinary
monomial, including those below the leading face.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m d N : ℕ} {K : Type} [CommRing K]

noncomputable def shrink (a : Mon (n+m)) : Mon n :=
  Finsupp.equivFunOnFinite.symm (orig a)

noncomputable def pad (m : ℕ) (a : Mon n) : Mon (n+m) :=
  Finsupp.equivFunOnFinite.symm
    (Fin.addCases (motive := fun _ : Fin (n+m) => ℕ) a (fun _ => 0))

theorem orig_pad (m : ℕ) (a : Mon n) : orig (pad m a) = (a : Power n) := by
  funext i
  simp [orig, pad]

theorem extra_pad (m : ℕ) (a : Mon n) : mass (extra (pad m a)) = 0 := by
  apply (mass_zero _).mpr
  intro j
  simp [extra, pad]

theorem shrink_pad (m : ℕ) (a : Mon n) : shrink (pad m a) = a := by
  apply Finsupp.ext
  intro i
  simp [shrink, orig_pad]

theorem pad_shrink (a : Mon (n+m)) (h : mass (extra a) = 0) : pad m (shrink a) = a := by
  apply Finsupp.ext
  have he : orig (pad m (shrink a)) = orig a := by
    rw [orig_pad]
    funext i
    simp [shrink]
  exact fun i => congrFun (key_ext he (extra_pad m _) h) i

noncomputable def project (m : ℕ) : Poly (n+m) K →ₐ[K] Poly n K :=
  aeval (Fin.addCases (motive := fun _ => Poly n K) X (fun _ => 0))

theorem project_monomial (a : Mon (n+m)) (c : K) :
    project m (monomial a c) =
      if mass (extra a) = 0 then monomial (shrink a) c else (0 : Poly n K) := by
  rw [project, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  by_cases h : mass (extra a) = 0
  · rw [if_pos h, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    have hz : ∀ j : Fin m, a (Fin.natAdd n j) = 0 := (mass_zero _).mp h
    simp [hz, shrink, orig]
  · rw [if_neg h]
    have hx : ∃ j, extra a j ≠ 0 := by
      exact not_forall.mp (fun hz => h ((mass_zero _).mpr hz))
    obtain ⟨j, hj⟩ := hx
    have hp : (∏ i : Fin m, (0 : Poly n K) ^ a (Fin.natAdd n i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [hp, mul_zero, mul_zero]

theorem project_coeff (P : Poly (n+m) K) (a : Mon n) :
    coeff a (project m P) = coeff (pad m a) P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single (pad m a)]
  · rw [project_monomial, if_pos (extra_pad m a), shrink_pad, coeff_monomial, if_pos rfl]
  · intro b _ hne
    rw [project_monomial]
    by_cases hb : mass (extra b) = 0
    · have hba : shrink b ≠ a := by
        intro he
        exact hne ((pad_shrink b hb).symm.trans (congrArg (pad m) he))
      rw [if_pos hb, coeff_monomial, if_neg hba]
    · rw [if_neg hb, coeff_zero]
  · intro h
    have hz : coeff (pad m a) P = 0 := by
      by_contra h'
      exact h (mem_support_iff.mpr h')
    simp [hz]

theorem restrict_terms_mem (P : Poly (n+m) K) (x : Term n K) :
    x ∈ restrict (terms P) ↔ x ∈ terms (project m P) := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy, hz⟩ := List.mem_filter.mp hy
    obtain ⟨a, ha, rfl⟩ := terms_mem.mp hy
    have zero : mass (extra a) = 0 := of_decide_eq_true hz
    have hc := project_coeff P (shrink a)
    rw [pad_shrink a zero] at hc
    have hm : shrink a ∈ (project m P).support := by
      rw [mem_support_iff, hc]
      exact mem_support_iff.mp ha
    apply terms_mem.mpr
    refine ⟨shrink a, hm, ?_⟩
    rw [hc]
    rfl
  · intro hx
    obtain ⟨a, ha, rfl⟩ := terms_mem.mp hx
    have hm : pad m a ∈ P.support := by
      rw [mem_support_iff, ← project_coeff]
      exact mem_support_iff.mp ha
    apply List.mem_map.mpr
    refine ⟨⟨pad m a, coeff (pad m a) P⟩,
      List.mem_filter.mpr ⟨terms_mem.mpr ⟨pad m a, hm, rfl⟩,
        decide_eq_true (extra_pad m a)⟩, ?_⟩
    simp only [restrictTerm, orig_pad, project_coeff]

theorem restrict_terms_nil (P : Poly (n+m) K) :
    (restrict (terms P) : Support n K) = [] ↔ project m P = 0 := by
  rw [← terms_nil, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  simp only [restrict_terms_mem]

end WScaling.Polynomial

end

section
/-
Degree bookkeeping for an affine pencil, entry by entry and in the
Leibniz formula. The sign of each permutation is just a scalar here.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m : ℕ} {K : Type} [CommRing K] {I J : Type} [Fintype I] [Fintype J]

theorem leibniz_individual (i : Fin n) (sign : J → K) (a : J → I → Poly n K)
    (c : I → ℕ) (h : ∀ j t, degreeOf i (a j t) ≤ c t) :
    degreeOf i (∑ j, C (sign j) * ∏ t, a j t) ≤ ∑ t, c t := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j _
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  exact Finset.sum_le_sum (fun t _ => h j t)

theorem leibniz_total (sign : J → K) (a : J → I → Poly n K)
    (c : I → ℕ) (h : ∀ j t, (a j t).totalDegree ≤ c t) :
    (∑ j, C (sign j) * ∏ t, a j t).totalDegree ≤ ∑ t, c t := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  exact Finset.sum_le_sum (fun t _ => h j t)

noncomputable def entry (a₀ : K) (a : Fin n → K) : Poly n K :=
  C a₀ + ∑ i, X i * C (a i)

noncomputable def withoutTerm (a₀ : K) (a : Fin n → K) (i : Fin n) : Poly n K :=
  C a₀ + ∑ j ∈ Finset.univ.erase i, X j * C (a j)

theorem entry_omit (a₀ : K) (a : Fin n → K) (i : Fin n) :
    entry a₀ a = withoutTerm a₀ a i + X i * C (a i) := by
  unfold entry withoutTerm
  rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem omit_degree [Nontrivial K] (a₀ : K) (a : Fin n → K) (i : Fin n) :
    degreeOf i (withoutTerm a₀ a i) ≤ 0 := by
  unfold withoutTerm
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · simp
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    apply (degreeOf_mul_C_le _ _ _).trans
    rw [degreeOf_X, if_neg (Ne.symm hji)]

theorem entry_total [Nontrivial K] (a₀ : K) (a : Fin n → K) :
    (entry a₀ a).totalDegree ≤ 1 := by
  unfold entry
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    simp

def appendFun {α : Type} (a : Fin n → α) (b : Fin m → α) : Fin (n+m) → α :=
  Fin.addCases (motive := fun _ => α) a b

theorem project_entry (a₀ : K) (a : Fin n → K) (b : Fin m → K) :
    project m (entry a₀ (appendFun a b)) = entry a₀ a := by
  unfold entry
  rw [Fin.sum_univ_add]
  simp [project, appendFun, algebraMap_eq]

theorem eval_entry (a₀ : K) (a : Fin n → K) (v : Fin n → K) :
    MvPolynomial.eval v (entry a₀ a) = a₀ + ∑ i, v i * a i := by
  simp [entry]

end WScaling.Polynomial

end

section
/-
An actual substitution into Laurent polynomials with multivariate
coefficients. AddMonoidAlgebra over the additive integers is the definition
of LaurentPolynomial used by mathlib. No assumption on characteristic.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m d N : ℕ} {K : Type} [CommRing K] {w : Weight n} {P : Poly n K}

abbrev Laurent (n : ℕ) (K : Type) [CommRing K] := AddMonoidAlgebra (Poly n K) ℤ

noncomputable def weight (w : Weight n) : Poly n K →+* Laurent n K :=
  eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp C)
    (fun i => AddMonoidAlgebra.single (w i) (X i))

theorem weight_C (w : Weight n) (c : K) :
    weight w (C c) = AddMonoidAlgebra.single 0 (C c : Poly n K) := by
  rw [weight, eval₂Hom_C]
  rfl

theorem weight_X (w : Weight n) (i : Fin n) :
    weight w (X i : Poly n K) = AddMonoidAlgebra.single (w i) (X i) := by
  rw [weight, eval₂Hom_X']

theorem single_product {I : Type} (s : Finset I) (v : I → ℤ) (f : I → Poly n K) :
    (∏ i ∈ s, AddMonoidAlgebra.single (v i) (f i)) =
      AddMonoidAlgebra.single (∑ i ∈ s, v i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact AddMonoidAlgebra.one_def
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      AddMonoidAlgebra.single_mul_single]

theorem weight_monomial (w : Weight n) (a : Mon n) (c : K) :
    weight w (monomial a c) = AddMonoidAlgebra.single (dot w a) (monomial a c) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, weight_C, map_prod]
  simp only [map_pow, weight_X, AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  rw [single_product, AddMonoidAlgebra.single_mul_single, zero_add, dot_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem weight_expansion (w : Weight n) (P : Poly n K) (j : ℤ) :
    weight w P j = ∑ a ∈ P.support,
      if dot w a = j then monomial a (coeff a P) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum]
  simp only [weight_monomial]
  change (∑ a ∈ P.support, Finsupp.single (dot w a) (monomial a (coeff a P))) j = _
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem weight_coeff (w : Weight n) (P : Poly n K) (j : ℤ) (a : Mon n) :
    coeff a (weight w P j) = if dot w a = j then coeff a P else 0 := by
  rw [weight_expansion, coeff_sum, Finset.sum_eq_single a]
  · split <;> simp
  · intro b _ hne
    split <;> simp [coeff_monomial, hne]
  · intro h
    simp [notMem_support_iff.mp h]

theorem weight_nil (w : Weight n) (P : Poly n K) : weight w P = 0 ↔ P = 0 := by
  constructor
  · intro h
    apply MvPolynomial.eq_zero_iff.mpr
    intro a
    have he := weight_coeff w P (dot w a) a
    rw [h, if_pos rfl] at he
    exact he.symm.trans (coeff_zero _)
  · rintro rfl
    exact map_zero _

/-- A finite Laurent degree and the original monomial and coefficient attaining it. -/
def Highest (L : Laurent n K) (r : Witness n K) : Prop :=
  (∀ j : ℤ, r.degree < j → L j = 0) ∧ L r.degree ≠ 0 ∧
  ∃ a : Mon n, r.winner.key = a ∧ coeff a (L r.degree) = r.winner.coeff ∧ r.winner.coeff ≠ 0

theorem Attains.highest {r : Witness n K} (h : Attains P w r) :
    Highest (weight w P) r := by
  obtain ⟨⟨a, hk, hc, hn, hv⟩, hm⟩ := h
  rw [← dot_sum] at hv
  have he : coeff a (weight w P r.degree) = r.winner.coeff := by
    rw [weight_coeff, if_pos hv, hc]
  have hz : r.winner.coeff ≠ 0 := hc.symm ▸ hn
  refine ⟨?_, ?_, a, hk, he, hz⟩
  · intro j hj
    apply MvPolynomial.eq_zero_iff.mpr
    intro b
    rw [weight_coeff]
    split
    next hb =>
      by_contra hnz
      have hh := hm b hnz
      rw [← dot_sum] at hh
      omega
    next => rfl
  · intro hzero
    rw [hzero, coeff_zero] at he
    exact hz he.symm

end WScaling.Polynomial

end
