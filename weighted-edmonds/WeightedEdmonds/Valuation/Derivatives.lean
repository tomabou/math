import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

section
/-!
# A uniform finite bound for decreasing precision

A colour consists of a change counter and a finite set of nonpivot rows.
Only its cardinality and the counter are monotone. Individual rows are
allowed to disappear. A row with a stable smaller ancestor is forced.
This file proves a bound on sequences exhibiting strictly more rows than
are forced at every step. There is no parameter for the number of precision
samples in the bound.

The finite-branching height construction follows the style of the supplied
unweighted OI.lean. The transition relation and its termination argument
are different.
-/

set_option autoImplicit false

namespace Weighted.Falling

variable {α : Type*}

abbrev Colour (α : Type*) := ℕ × Finset α
abbrev Node (α : Type*) := ℕ × List (Colour α)

/-- The colour observed later in a traversal from fine to coarse. -/
def Later (x y : Colour α) : Prop :=
  x.1 ≤ y.1 ∧ x.2.card ≤ y.2.card ∧ (x.1 = y.1 → x.2 = y.2)

instance [DecidableEq α] (x y : Colour α) : Decidable (Later x y) := by
  unfold Later
  infer_instance

theorem Later.refl (x : Colour α) : Later x x := ⟨le_rfl, le_rfl, fun _ => rfl⟩

theorem Later.trans {x y z : Colour α} (h : Later x y) (g : Later y z) : Later x z := by
  refine ⟨h.1.trans g.1, h.2.1.trans g.2.1, fun e => ?_⟩
  have e₁ := h.1.antisymm (g.1.trans_eq e.symm)
  exact (h.2.2 e₁).trans (g.2.2 (e₁.symm.trans e))

/-- A finite menu of possible colours is specified for each arity.
The pool contains all possible row positions at this arity. -/
structure Schema (α : Type*) where
  k : ℕ → ℕ
  mono : Monotone k
  pool : ℕ → Finset α
  menu : ℕ → Finset (Colour α)
  subset_pool : ∀ n c, c ∈ menu n → c.2 ⊆ pool n
  r : α → α → Prop
  wqo : WellQuasiOrdered r

def readAt (x : Node α) (n : ℕ) : Colour α := x.2[n]?.getD (0, ∅)

def pack (j h : ℕ) (p : ℕ → Colour α) : Node α :=
  (j, List.ofFn (fun i : Fin (h+1) => p i.val))

@[simp] theorem read_pack {n h : ℕ} (j : ℕ) (p : ℕ → Colour α) (hn : n ≤ h) :
    readAt (pack j h p) n = p n := by
  simp only [readAt, pack, List.getElem?_ofFn, dif_pos (Nat.lt_succ_of_le hn), Option.getD_some]

namespace Schema
variable (D : Schema α) [DecidableEq α]

def nodes (j : ℕ) : Finset (Node α) :=
  (Fintype.piFinset (fun i : Fin (D.k (j+1)+1) => D.menu i.val)).image
    (fun p => (j, List.ofFn p))

theorem pack_mem (j : ℕ) (p : ℕ → Colour α) (hp : ∀ n ≤ D.k (j+1), p n ∈ D.menu n) :
    pack j (D.k (j+1)) p ∈ D.nodes j := by
  exact Finset.mem_image.mpr ⟨(fun i => p i.val),
    Fintype.mem_piFinset.mpr (fun i => hp i.val (Nat.le_of_lt_succ i.isLt)), rfl⟩

theorem read_mem {j : ℕ} {x : Node α} (hx : x ∈ D.nodes j) {n : ℕ} (hn : n ≤ D.k (j+1)) :
    readAt x n ∈ D.menu n := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
  have lt := Nat.lt_succ_of_le hn
  have h := Fintype.mem_piFinset.mp hf ⟨n, lt⟩
  simpa only [readAt, List.getElem?_ofFn, dif_pos lt, Option.getD_some] using h

/-- A stable lower-level nonpivot forces all its descendants. -/
def Forced (x y : Node α) (u : α) : Prop :=
  ∃ n ∈ Finset.range (D.k x.1 + 1), (readAt x n).1 = (readAt y n).1 ∧
    ∃ v ∈ (readAt x n).2, D.r v u

variable [DecidableRel D.r]

instance (x y : Node α) (u : α) : Decidable (D.Forced x y u) := by
  unfold Forced
  infer_instance

def forcedRows (x y : Node α) : Finset α :=
  (D.pool (D.k (x.1+1))).filter (D.Forced x y)

/-- The next level fits the old one at all overlapping arities, and
its row count is strictly larger than the number forced by stable rows. -/
def Step (x y : Node α) : Prop :=
  y.1 = x.1 + 1 ∧ x ∈ D.nodes x.1 ∧ y ∈ D.nodes y.1 ∧
  (∀ n ∈ Finset.range (D.k (x.1+1) + 1), Later (readAt x n) (readAt y n)) ∧
  (D.forcedRows x y).card < (readAt y (D.k (x.1+1))).2.card

instance (x y : Node α) : Decidable (D.Step x y) := by
  unfold Step
  infer_instance

section Chain
variable {D} {g : ℕ → Node α} (hg : ∀ i, D.Step (g i) (g (i+1)))
include hg

theorem index_le {i j : ℕ} (hij : i ≤ j) : (g i).1 ≤ (g j).1 := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [(hg j).1]; exact Nat.le_succ_of_le ih

theorem read_later {i j n : ℕ} (hij : i ≤ j) (hn : n ≤ D.k ((g i).1+1)) :
    Later (readAt (g i) n) (readAt (g j) n) := by
  induction j, hij using Nat.le_induction with
  | base => exact Later.refl _
  | succ j h ih =>
    have le := hn.trans (D.mono (Nat.succ_le_succ (index_le hg h)))
    exact ih.trans ((hg j).2.2.2.1 n (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))

theorem read_menu {i j n : ℕ} (hij : i ≤ j) (hn : n ≤ D.k ((g i).1+1)) :
    readAt (g j) n ∈ D.menu n :=
  D.read_mem (hg j).2.1 (hn.trans (D.mono (Nat.succ_le_succ (index_le hg hij))))

/-- From any stage on, a fixed available level eventually stops changing. -/
theorem stationary (i n : ℕ) (hn : n ≤ D.k ((g i).1+1)) :
    ∃ t ≥ i, ∀ l ≥ t, readAt (g l) n = readAt (g t) n := by
  classical
  let seen := (D.menu n).filter fun c => ∃ j ≥ i, c = readAt (g j) n
  have hi : readAt (g i) n ∈ seen :=
    Finset.mem_filter.mpr ⟨read_menu hg le_rfl hn, i, le_rfl, rfl⟩
  obtain ⟨c,hc,hmax⟩ := seen.exists_max_image Prod.fst ⟨_,hi⟩
  obtain ⟨t,ht,rfl⟩ := (Finset.mem_filter.mp hc).2
  refine ⟨t,ht,fun l hl => ?_⟩
  have htl := read_later hg hl (hn.trans (D.mono (Nat.succ_le_succ (index_le hg ht))))
  have e := htl.1.antisymm (hmax _ (Finset.mem_filter.mpr
    ⟨read_menu hg (ht.trans hl) hn,l,ht.trans hl,rfl⟩))
  exact Prod.ext e.symm (htl.2.2 e).symm

/-- At each step choose a row from the *eventual* colour of the next
arity. It was not forced at this step. -/
theorem escape (i : ℕ) :
    ∃ t > i, ∃ u, ¬ D.Forced (g i) (g (i+1)) u ∧
      ∀ l ≥ t, ∀ v, D.r u v → D.Forced (g l) (g (l+1)) v := by
  let n := D.k ((g i).1+1)
  have hn : n ≤ D.k ((g (i+1)).1+1) := D.mono (by rw [(hg i).1]; exact Nat.le_succ _)
  obtain ⟨t,ht,hs⟩ := stationary hg (i+1) n hn
  have later := read_later hg ht hn
  have lt : (D.forcedRows (g i) (g (i+1))).card < (readAt (g t) n).2.card :=
    lt_of_lt_of_le (hg i).2.2.2.2 later.2.1
  have pool := D.subset_pool n _ (read_menu hg ht hn)
  have ex : ∃ u ∈ (readAt (g t) n).2, ¬ D.Forced (g i) (g (i+1)) u := by
    by_contra! bad
    apply not_le_of_gt lt
    exact Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨pool hu,bad u hu⟩)
  obtain ⟨u,hu,hbad⟩ := ex
  refine ⟨t,ht,u,hbad,fun l hl v hv => ?_⟩
  have hnl : n ≤ D.k (g l).1 := by
    apply D.mono
    rw [← (hg i).1]
    exact index_le hg (ht.trans hl)
  refine ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hnl),?_⟩
  rw [hs l hl, hs (l+1) (Nat.le_succ_of_le hl)]
  exact ⟨rfl,u,hu,hv⟩

end Chain

/-- Passing from step i to the stabilization time of its next arity
would give an infinite bad subsequence for the row quasi-order. -/
theorem step_wf : WellFounded (fun y x => D.Step x y) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨g,hg⟩
  change ∀ i, D.Step (g i) (g (i+1)) at hg
  choose t ht u bad good using escape hg
  let f : ℕ → ℕ := Nat.rec 0 (fun _ x => t x)
  have fs : StrictMono f := strictMono_nat_of_lt_succ (fun i => ht (f i))
  obtain ⟨a,b,hab,hr⟩ := D.wqo (fun i => u (f i))
  exact bad (f b) (good (f a) (f b) (fs.monotone hab) _ hr)

/-- The recursive bound counts the current node. Only the finite
menu at the next arity is tried at each recursive call. -/
def height (x : Node α) : ℕ :=
  D.step_wf.fix (C := fun _ => ℕ) (fun a rec =>
    1 + (D.nodes (a.1+1)).sup (fun y =>
      if h : D.Step a y then rec y h else 0)) x

theorem height_eq (x : Node α) : D.height x =
    1 + (D.nodes (x.1+1)).sup (fun y =>
      if D.Step x y then D.height y else 0) := by
  unfold height
  rw [WellFounded.fix_eq]
  simp

theorem height_strict {x y : Node α} (h : D.Step x y) : D.height y < D.height x := by
  have hm : y ∈ D.nodes (x.1+1) := by rw [← h.1]; exact h.2.2.1
  have le := Finset.le_sup (f := fun z => if D.Step x z then D.height z else 0) hm
  simp only [if_pos h] at le
  rw [height_eq D x]
  exact lt_of_le_of_lt le (by rw [Nat.add_comm 1]; exact Nat.lt_succ_self _)

def depth : ℕ := (D.nodes 0).sup D.height + 1

/-- A string of depth consecutive exceptional transitions is impossible. -/
theorem depth_bound (x : ℕ → Node α) (h0 : x 0 ∈ D.nodes 0) :
    ¬ (∀ j < D.depth, D.Step (x j) (x (j+1))) := by
  intro hs
  have aux (i : ℕ) (hi : i ≤ D.depth) : D.height (x i) + i ≤ D.height (x 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt := D.height_strict (hs i hi)
      have le := ih (Nat.le_of_succ_le hi)
      omega
  have le := aux D.depth le_rfl
  have lt : D.height (x 0) < D.depth :=
    Nat.lt_succ_of_le (Finset.le_sup (f := D.height) h0)
  omega

end Schema
end Weighted.Falling

end

/-!
# Translation fibers of Hasse-closed lists

A homogeneous generating list over E is evaluated in any extension field Ω.
We allow Hasse coefficients to belong to the algebra generated by the list.
For the application they even belong to its linear span. The set of
differences of points in a common fiber is a linear subspace, and the
fibers are exactly its cosets.
-/

noncomputable section

namespace Weighted.Hasse

open MvPolynomial Set

variable {I E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

def expand : MvPolynomial I E →ₐ[E] MvPolynomial I (MvPolynomial I E) :=
  aeval (fun i ↦ C (X i) + X i)

/-- Hasse differentiation is coefficient extraction, including in characteristic p. -/
def Closed (S : Set (MvPolynomial I E)) :=
  ∀ f ∈ S, ∀ a, coeff a (expand f) ∈ Algebra.adjoin E S

def Graded (S : Set (MvPolynomial I E)) :=
  ∀ f ∈ S, ∃ j, f.IsHomogeneous j

def Same (S : Set (MvPolynomial I E)) (u v : I → Ω) :=
  Set.EqOn (aeval u : MvPolynomial I E →ₐ[E] Ω) (aeval v) S

theorem evaluate (p : MvPolynomial I E) (u v : I → Ω) :
    eval v (map (aeval u : MvPolynomial I E →ₐ[E] Ω).toRingHom (expand p)) =
      aeval (u+v) p := by
  have he : (aevalTower (aeval u : MvPolynomial I E →ₐ[E] Ω) v).comp expand =
      aeval (u+v) := by
    ext i
    simp [expand]
  rw [← eval₂_eq_eval_map]
  exact DFunLike.congr_fun he p

theorem translate {S : Set (MvPolynomial I E)} (hc : Closed S)
    {u v : I → Ω} (he : Same S u v) (z : I → Ω) : Same S (u+z) (v+z) := by
  intro p hp
  have hm : map (aeval u : MvPolynomial I E →ₐ[E] Ω).toRingHom (expand p) =
      map (aeval v : MvPolynomial I E →ₐ[E] Ω).toRingHom (expand p) := by
    ext a
    rw [coeff_map, coeff_map]
    exact (AlgHom.eqOn_adjoin_iff.mpr he) (hc p hp a)
  rw [← evaluate p u z, ← evaluate p v z, hm]

theorem hom_scale {p : MvPolynomial I E} {j : ℕ} (hp : p.IsHomogeneous j)
    (c : Ω) (u : I → Ω) : aeval (c • u) p = c^j * aeval u p := by
  rw [as_sum p, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdeg : ∑ i ∈ a.support, a i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp ha)
  rw [aeval_monomial, aeval_monomial]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  exact mul_left_comm _ _ _

theorem scale {S : Set (MvPolynomial I E)} (hg : Graded S)
    {u v : I → Ω} (he : Same S u v) (c : Ω) : Same S (c • u) (c • v) := by
  intro p hp
  obtain ⟨j, hj⟩ := hg p hp
  rw [hom_scale hj, hom_scale hj, he hp]

variable (Ω) in
/-- One may read the linear stabilizer directly from the fiber over zero. -/
def space {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S) :
    Submodule Ω (I → Ω) where
  carrier := {u | Same S u 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro u v hu hv
    have h := translate hc hu v
    rw [zero_add] at h
    exact Set.EqOn.trans h hv
  smul_mem' c _ hu := by simpa only [smul_zero] using scale hg hu c

theorem fiber {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    (u v : I → Ω) : Same S u v ↔ u-v ∈ space Ω hc hg := by
  change Same S u v ↔ Same S (u-v) 0
  constructor
  · intro h
    simpa only [sub_eq_add_neg, add_neg_cancel] using translate hc h (-v)
  · intro h
    simpa only [sub_add_cancel, zero_add] using translate hc h v

theorem stabilizes {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    (v : I → Ω) : v ∈ space Ω hc hg ↔ ∀ u, Same S (u+v) u := by
  simp only [fiber hc hg, add_sub_cancel_left, forall_const]

end Weighted.Hasse

end

/-!
# Moving a transcendental element

A field-theoretic proof of the dimension calculation in Section 14 uses
this lemma. Over an arbitrary base field, every element of an algebraically
closed extension that is fixed by all embeddings over the base is algebraic.
We only need this implication and it holds without a separability assumption.
-/

noncomputable section

namespace Weighted.Movable

open Algebra MvPolynomial Set
open scoped IntermediateField.algebraAdjoinAdjoin

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

/-- Translating a finite or infinite independent family by one. -/
theorem independent_shift {ι : Type} {x : ι → Ω} (hi : AlgebraicIndependent E x) :
    AlgebraicIndependent E (fun i ↦ x i + 1) := by
  let τ : MvPolynomial ι E →ₐ[E] MvPolynomial ι E := aeval (fun i : ι ↦ (X i : MvPolynomial ι E) + 1)
  let ρ : MvPolynomial ι E →ₐ[E] MvPolynomial ι E := aeval (fun i : ι ↦ (X i : MvPolynomial ι E) - 1)
  have hcomp : ρ.comp τ = AlgHom.id E (MvPolynomial ι E) := by
    ext i
    simp [ρ, τ]
  have hinj : Function.Injective τ :=
    Function.LeftInverse.injective (g := ρ) (fun p ↦ DFunLike.congr_fun hcomp p)
  rw [algebraicIndependent_iff_injective_aeval] at hi ⊢
  have he : (aeval (fun i ↦ x i + 1) : MvPolynomial ι E →ₐ[E] Ω) =
      (aeval x).comp τ := by
    ext i
    simp [τ]
  rw [he]
  exact hi.comp hinj

variable [IsAlgClosed Ω]

/-- Extend the shift from the polynomial subalgebra to its field of
fractions and then to the ambient algebraically closed field. -/
theorem move_basis {ι : Type} {x : ι → Ω} (hb : IsTranscendenceBasis E x) :
    ∃ σ : Ω →ₐ[E] Ω, ∀ i, σ (x i) = x i + 1 := by
  let A := adjoin E (range x)
  let F := IntermediateField.adjoin E (range x)
  let f : A →ₐ[E] Ω := (aeval (fun i ↦ x i + 1)).comp hb.1.repr
  have hinj : Function.Injective f :=
    (algebraicIndependent_iff_injective_aeval.mp (independent_shift hb.1)).comp
      hb.1.aevalEquiv.symm.injective
  let g : F →ₐ[E] Ω := IsFractionRing.liftAlgHom hinj
  haveI : Algebra.IsAlgebraic F Ω := hb.isAlgebraic_field
  obtain ⟨σ, hσ⟩ :=
    IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := Ω) g
  refine ⟨σ, fun i ↦ ?_⟩
  let a : A := hb.1.aevalEquiv (X i)
  have ha : algebraMap A Ω a = x i := by
    change algebraMap (adjoin E (range x)) Ω (hb.1.aevalEquiv (X i)) = _
    rw [hb.1.algebraMap_aevalEquiv, aeval_X]
  calc
    σ (x i) = σ (algebraMap A Ω a) := congrArg σ ha.symm
    _ = g (algebraMap A F a) := DFunLike.congr_fun hσ (algebraMap A F a)
    _ = f a := by
      simp only [g, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      rfl
    _ = x i + 1 := by
      change aeval (fun j ↦ x j + 1) (hb.1.aevalEquiv.symm (hb.1.aevalEquiv (X i))) = _
      rw [AlgEquiv.symm_apply_apply, aeval_X]

theorem move {a : Ω} (ha : Transcendental E a) :
    ∃ σ : Ω →ₐ[E] Ω, σ a ≠ a := by
  have hi : AlgebraicIndepOn E id ({a} : Set Ω) :=
    (algebraicIndependent_singleton_iff (R := E)
      (x := id ∘ ((↑) : ({a} : Set Ω) → Ω)) ⟨a, rfl⟩).mpr ha
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨σ, hσ⟩ := move_basis hb
  have h : σ a = a + 1 := hσ (⟨a, hs rfl⟩ : s)
  exact ⟨σ, by rw [h]; simp⟩

theorem algebraic_of_fixed (E : Type) [Field E] [Algebra E Ω] (a : Ω)
    (h : ∀ σ : Ω →ₐ[E] Ω, σ a = a) : IsAlgebraic E a := by
  by_contra h'
  obtain ⟨σ, hh⟩ := move (show Transcendental E a from h')
  exact hh (h σ)

end Weighted.Movable

end

section
/-!
# Canonical precision thresholds

At stage j take the minimum, over all tuples of size k(j+1) in the
original set, of the last bad sample below the previous threshold.
This works before any Ramsey thinning and avoids comparing different runs.
The sample 0 is a sentinel, and real samples are indexed by 1 through P.
-/

set_option autoImplicit false

namespace Weighted.Falling

variable {α ι : Type*}

structure Samples (D : Schema α) (ι : Type*) where
  P : ℕ
  col : Finset ι → ℕ → Colour α
  valid : ∀ T q, col T q ∈ D.menu T.card
  trend : ∀ T p q, q ≤ p → Later (col T p) (col T q)
  /-- A row of Q is carried to a row of T by the given inclusion. -/
  carries : Finset ι → Finset ι → α → α → Prop
  embed : ∀ (T : Finset ι) n, n ≤ T.card → ∀ x ∈ D.pool n, ∀ y ∈ D.pool T.card,
    D.r x y → ∃ Q ⊆ T, Q.card = n ∧ carries Q T x y
  inheritRow : ∀ (Q T : Finset ι), Q ⊆ T → ∀ q x y, carries Q T x y →
    x ∈ (col Q q).2 → y ∈ (col T q).2

namespace Samples
variable {D : Schema α} (S : Samples D ι)

def Covered (T : Finset ι) (q h : ℕ) (y : α) : Prop :=
  ∃ Q ⊆ T, Q.card ≤ h ∧ ∃ x ∈ (S.col Q q).2, S.carries Q T x y

def Bad (T : Finset ι) (j q : ℕ) : Prop :=
  ∃ y ∈ (S.col T q).2, ¬ S.Covered T q (D.k j) y

open scoped Classical in
noncomputable def marks (T : Finset ι) (j p : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (p+1)).filter (fun q => S.Bad T j q))

noncomputable def last (T : Finset ι) (j p : ℕ) : ℕ :=
  (S.marks T j p).max' ⟨0,Finset.mem_insert_self _ _⟩

theorem last_spec (T : Finset ι) (j p : ℕ) :
    S.last T j p = 0 ∨ (S.last T j p ≤ p ∧ S.Bad T j (S.last T j p)) := by
  have h : S.last T j p ∈ S.marks T j p := Finset.max'_mem _ _
  simpa only [marks, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff] using h

theorem le_last {T : Finset ι} {j p q : ℕ} (hq : q ≤ p) (hb : S.Bad T j q) :
    q ≤ S.last T j p := by
  classical
  have h : q ∈ S.marks T j p := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq),hb⟩)
  exact Finset.le_max' _ _ h

theorem last_mono (T : Finset ι) (j : ℕ) {p p' : ℕ} (h : p ≤ p') :
    S.last T j p ≤ S.last T j p' := by
  rcases S.last_spec T j p with e|⟨hle,hb⟩
  · rw [e]; exact Nat.zero_le _
  exact S.le_last (hle.trans h) hb

noncomputable def candidates (R : Finset ι) (j p : ℕ) : Finset ℕ :=
  insert p ((R.powersetCard (D.k (j+1))).image (fun T => S.last T j p))

noncomputable def cut (R : Finset ι) (j p : ℕ) : ℕ :=
  (S.candidates R j p).min' ⟨p,Finset.mem_insert_self _ _⟩

theorem cut_spec (R : Finset ι) (j p : ℕ) :
    S.cut R j p = p ∨ ∃ T ⊆ R, T.card = D.k (j+1) ∧ S.last T j p = S.cut R j p := by
  have h : S.cut R j p ∈ S.candidates R j p := Finset.min'_mem _ _
  simpa only [candidates, Finset.mem_insert, Finset.mem_image, Finset.mem_powersetCard,
    and_assoc] using h

theorem cut_le (R : Finset ι) (j p : ℕ) : S.cut R j p ≤ p :=
  Finset.min'_le (S.candidates R j p) p (Finset.mem_insert_self _ _)

theorem cut_le_last {R T : Finset ι} (j p : ℕ) (hT : T ⊆ R)
    (hc : T.card = D.k (j+1)) : S.cut R j p ≤ S.last T j p := by
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨T,Finset.mem_powersetCard.mpr ⟨hT,hc⟩,rfl⟩)

theorem cut_mono {R R' : Finset ι} (j : ℕ) {p p' : ℕ} (hR : R' ⊆ R) (h : p ≤ p') :
    S.cut R j p ≤ S.cut R' j p' := by
  rcases S.cut_spec R' j p' with e|⟨T,hT,hc,he⟩
  · exact (S.cut_le R j p).trans (h.trans_eq e.symm)
  exact ((S.cut_le_last j p (hT.trans hR) hc).trans (S.last_mono T j h)).trans_eq he

noncomputable def bound (R : Finset ι) : ℕ → ℕ :=
  Nat.rec S.P (fun j p => S.cut R j p)

theorem bound_mono {R R' : Finset ι} (hR : R' ⊆ R) (j : ℕ) :
    S.bound R j ≤ S.bound R' j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact S.cut_mono j hR ih

theorem bound_desc (R : Finset ι) {i j : ℕ} (hij : i ≤ j) :
    S.bound R j ≤ S.bound R i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (S.cut_le R j (S.bound R j)).trans ih

/-- Positive adjacent thresholds force every tuple between them to be
bad at some intermediate sample (endpoints allowed). -/
theorem bad_between {R T : Finset ι} {j : ℕ}
    (hT : T ⊆ R) (hc : T.card = D.k (j+1)) (hp : 0 < S.bound R (j+1)) :
    ∃ q, S.bound R (j+1) ≤ q ∧ q ≤ S.bound R j ∧ S.Bad T j q := by
  have hle : S.bound R (j+1) ≤ S.last T j (S.bound R j) :=
    S.cut_le_last j _ hT hc
  rcases S.last_spec T j (S.bound R j) with he|h
  · exact ((lt_of_lt_of_le hp hle).ne' he).elim
  exact ⟨_,hle,h⟩

variable [DecidableEq α] [DecidableRel D.r]

noncomputable def active (R : Finset ι) (p : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (D.depth+1)).filter fun j => p ≤ S.bound R j)

noncomputable def index (R : Finset ι) (p : ℕ) : ℕ :=
  (S.active R p).max' ⟨0,Finset.mem_insert_self _ _⟩

noncomputable def beta (R : Finset ι) (p : ℕ) : ℕ := D.k (S.index R p)

theorem index_spec (R : Finset ι) {p : ℕ} (hp : p ≤ S.P) :
    S.index R p ≤ D.depth ∧ p ≤ S.bound R (S.index R p) := by
  have h : S.index R p ∈ S.active R p := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with e | he
  · rw [e]; exact ⟨Nat.zero_le _,hp⟩
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp he).1),
    (Finset.mem_filter.mp he).2⟩

theorem le_index {R : Finset ι} {p j : ℕ} (hj : j ≤ D.depth) (h : p ≤ S.bound R j) :
    j ≤ S.index R p := by
  have he : j ∈ S.active R p := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),h⟩)
  exact Finset.le_max' _ _ he

theorem beta_mono {R R' : Finset ι} {p q : ℕ} (hp : p ≤ S.P) (hR : R' ⊆ R) (hq : q ≤ p) :
    S.beta R p ≤ S.beta R' q := by
  obtain ⟨hj,hle⟩ := S.index_spec R hp
  exact D.mono (S.le_index hj (hq.trans (hle.trans (S.bound_mono hR _))))

/-- At a positive precision there is a single tuple such that all its
exceptional samples are strictly earlier and already allow the next size. -/
theorem select_of_stop {R : Finset ι} {p : ℕ} (hp : p ≤ S.P) (pos : 0 < p)
    (stop : S.bound R D.depth = 0) :
    ∃ j < D.depth, S.beta R p = D.k j ∧
      ∃ T ⊆ R, T.card = D.k (j+1) ∧
        ∀ q ≤ p, S.Bad T j q → q < p ∧ D.k (j+1) ≤ S.beta R q := by
  let j := S.index R p
  obtain ⟨hj,hle⟩ := S.index_spec R hp
  have hj' : j < D.depth := lt_of_le_of_ne hj (by
    intro e
    change p ≤ S.bound R j at hle
    rw [e,stop] at hle
    exact pos.not_ge hle)
  have lt : S.bound R (j+1) < p := by
    by_contra! h
    exact (Nat.not_succ_le_self j) (S.le_index hj' h)
  rcases S.cut_spec R j (S.bound R j) with e|⟨T,hT,hc,he⟩
  · have eq : S.bound R (j+1) = S.bound R j := e
    exact ((lt_of_lt_of_le lt hle).ne eq).elim
  refine ⟨j,hj',rfl,T,hT,hc,fun q hq bad => ?_⟩
  have h : q ≤ S.bound R (j+1) :=
    (S.le_last (hq.trans hle) bad).trans_eq he
  exact ⟨lt_of_le_of_lt h lt,D.mono (S.le_index hj' h)⟩

end Samples
end Weighted.Falling

end

/-!
# Counting the independent tests via a coordinate projection

Let E contain the coefficients of a homogeneous Hasse-closed list S.
Evaluate S at a generic u in an algebraically closed extension Ω. Assume
the common translation space D projects bijectively onto coordinates J.

* Subtract the element of D with coordinates u|J. The values depend on at
  most as many elements as there are coordinates outside J.
* An embedding fixing the values and u|J has to fix u, by injectivity on D.
  Therefore each entry of u is algebraic over that field.

This proves the transcendence degree formula without using a rank
criterion for differentials.
-/

noncomputable section

namespace Weighted.Fiber

open Algebra MvPolynomial Set Weighted.Hasse
open scoped IntermediateField.algebraAdjoinAdjoin

variable {I E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem gen_bound (E : Type) [Field E] [Algebra E Ω] (u : I → Ω) :
    trdeg E (IntermediateField.adjoin E (range u)) ≤ Cardinal.mk I := by
  rw [← trdeg_add_eq E (Algebra.adjoin E (range u)),
    trdeg_eq_zero (R := Algebra.adjoin E (range u)), add_zero]
  rw [adjoin_range_eq_range_aeval]
  exact (trdeg_le_of_surjective _ (aeval u : MvPolynomial I E →ₐ[E] Ω).rangeRestrict_surjective).trans_eq
    (by rw [trdeg_of_isDomain, Cardinal.lift_id])

/-- If an independent tuple is algebraic over B, B has at least that
many independent elements over the same base. -/
theorem gen_lower {B : Type} [Field B] [Algebra E B] [Algebra B Ω] [IsScalarTower E B Ω]
    {u : I → Ω} (hu : AlgebraicIndependent E u) (ha : ∀ i, IsAlgebraic B (u i)) :
    Cardinal.mk I ≤ trdeg E B := by
  let C := IntermediateField.adjoin B (range u)
  haveI : Algebra.IsAlgebraic B C := IntermediateField.isAlgebraic_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (ha i).isIntegral)
  let v : I → C := fun i ↦ ⟨u i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have hi : AlgebraicIndependent E v := AlgebraicIndependent.of_comp (C.val.restrictScalars E) hu
  have he : trdeg E C = trdeg E B := by
    rw [← trdeg_add_eq E B, trdeg_eq_zero (R := B), add_zero]
  exact hi.cardinalMk_le_trdeg.trans_eq he

def values (S : Set (MvPolynomial I E)) (u : I → Ω) : IntermediateField E Ω :=
  IntermediateField.adjoin E ((aeval u : MvPolynomial I E →ₐ[E] Ω) '' S)

def proj (D : Submodule Ω (I → Ω)) (J : Set I) : D →ₗ[Ω] (J → Ω) where
  toFun v j := v.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem upper {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    (u : I → Ω) (J : Set I) (hj : Function.Surjective (proj (space Ω hc hg) J)) :
    trdeg E (values S u) ≤ Cardinal.mk (Jᶜ : Set I) := by
  classical
  obtain ⟨d, hd⟩ := hj (fun j ↦ u j.val)
  let v := u - d.val
  have hs : Same S u v := (fiber hc hg u v).mpr (by
    rw [show u - v = d.val from sub_sub_cancel _ _]; exact d.property)
  let w : (Jᶜ : Set I) → Ω := fun i ↦ v i.val
  let A := IntermediateField.adjoin E (range w)
  have hv : range v ⊆ A := by
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ J
    · have he : d.val i = u i := congrFun hd ⟨i, h⟩
      rw [show v i = 0 from sub_eq_zero.mpr he.symm]
      exact A.zero_mem
    · exact IntermediateField.subset_adjoin E _ ⟨⟨i,h⟩,rfl⟩
  have hl : values S u ≤ A := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨f, hf, rfl⟩
    rw [hs hf]
    apply (Algebra.adjoin_le (S := A.toSubalgebra) hv)
    rw [adjoin_range_eq_range_aeval]
    exact ⟨f,rfl⟩
  exact (trdeg_le_of_injective (IntermediateField.inclusion hl)
    (IntermediateField.inclusion_injective hl)).trans (gen_bound E w)

theorem fixed_by_values {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    (u : I → Ω) (J : Set I) (hj : Function.Injective (proj (space Ω hc hg) J))
    (σ : Ω →ₐ[E] Ω) (hv : ∀ a ∈ values S u, σ a = a)
    (hs : ∀ j ∈ J, σ (u j) = u j) : σ ∘ u = u := by
  have he : Same S (σ ∘ u) u := by
    intro f hf
    change aeval (fun i ↦ σ (u i)) f = aeval u f
    rw [← comp_aeval]
    exact hv _ (IntermediateField.subset_adjoin E _ ⟨f, hf, rfl⟩)
  let d : space Ω hc hg := ⟨_, (fiber hc hg _ _).mp he⟩
  have h0 : proj (space Ω hc hg) J d = proj (space Ω hc hg) J 0 := by
    ext j
    exact sub_eq_zero.mpr (hs j.val j.property)
  exact sub_eq_zero.mp (congrArg Subtype.val (hj h0))

variable [IsAlgClosed Ω]

theorem lower {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    {u : I → Ω} (hu : AlgebraicIndependent E u)
    (J : Set I) (hj : Function.Injective (proj (space Ω hc hg) J)) :
    Cardinal.mk I ≤ trdeg E (values S u) + Cardinal.mk J := by
  let B := values S u
  let v : J → Ω := fun i ↦ u i.val
  let C := IntermediateField.adjoin B (range v)
  haveI : IsScalarTower E C Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ha : ∀ i, IsAlgebraic C (u i) := by
    intro i
    apply Weighted.Movable.algebraic_of_fixed
    intro σ
    have hv : ∀ a ∈ B, σ a = a := by
      intro a h
      exact (σ.restrictScalars B).commutes ⟨a,h⟩
    have hs : ∀ j ∈ J, σ (u j) = u j := by
      intro j h
      exact σ.commutes ⟨u j, IntermediateField.subset_adjoin B _ ⟨⟨j,h⟩,rfl⟩⟩
    exact congrFun (fixed_by_values hc hg u J hj (σ.restrictScalars E) hv hs) i
  have hl : Cardinal.mk I ≤ trdeg E C := gen_lower hu ha
  rw [← trdeg_add_eq E B] at hl
  exact hl.trans (add_le_add_right (gen_bound B v) _)

theorem count {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    {u : I → Ω} (hu : AlgebraicIndependent E u)
    (J : Set I) (hj : Function.Bijective (proj (space Ω hc hg) J)) :
    trdeg E (values S u) + Cardinal.mk J = Cardinal.mk I := by
  classical
  apply le_antisymm _ (lower hc hg hu J hj.1)
  refine (add_le_add_left (upper hc hg u J hj.2) _).trans_eq ?_
  rw [add_comm]
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
    Cardinal.mk_congr (Equiv.sumCompl (fun i ↦ i ∈ J))

end Weighted.Fiber

end

/-!
# Transferring a finite tuple between algebraically closed fields

Over a common domain R, the relations of a tuple v of size I can be
realized in an algebraically closed extension with I elements independent
over R. This is used with the domain of test residues. No passage to a
separable closure or to characteristic zero occurs.
-/

noncomputable section
namespace Weighted.Embed

open Algebra MvPolynomial Set

variable {R A B Ω : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
theorem faithful [Module.IsTorsionFree R Ω] [Algebra.IsAlgebraic R A]
    (f : A →ₐ[R] Ω) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra h
  obtain ⟨r,hr,c,hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h)
  have e := congrArg f hc
  rw [f.commutes,map_mul,ha,zero_mul] at e
  exact hr ((map_eq_zero_iff (algebraMap R Ω)
    (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)).mp e)

variable [FaithfulSMul R A]

theorem lift {I : Type} (h : trdeg R A ≤ Cardinal.mk I)
    {x : I → Ω} (hx : AlgebraicIndependent R x) :
    ∃ f : A →ₐ[R] Ω, Function.Injective f := by
  obtain ⟨S,hb⟩ := exists_isTranscendenceBasis R A
  obtain ⟨ι⟩ := (Cardinal.le_def S I).mp (hb.cardinalMk_eq_trdeg.le.trans h)
  let T := adjoin R (range (Subtype.val : S → A))
  let θ : T →ₐ[R] Ω := (aeval (x ∘ ι)).comp hb.1.repr
  have hi : Function.Injective θ :=
    (algebraicIndependent_iff_injective_aeval.mp (hx.comp ι ι.injective)).comp
      hb.1.aevalEquiv.symm.injective
  letI : Algebra T Ω := θ.toRingHom.toAlgebra
  haveI : Module.IsTorsionFree T Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  haveI : Algebra.IsAlgebraic T A := hb.isAlgebraic
  let f : A →ₐ[T] Ω := IsAlgClosed.lift
  haveI : IsScalarTower R T Ω := IsScalarTower.of_algebraMap_eq fun a ↦ (θ.commutes a).symm
  exact ⟨f.restrictScalars R,faithful f⟩

theorem transport {I : Type} (v : I → A)
    {x : I → Ω} (hx : AlgebraicIndependent R x) :
    ∃ w : I → Ω, ∀ p : MvPolynomial I R, aeval v p = 0 ↔ aeval w p = 0 := by
  let T := adjoin R (range v)
  have h : trdeg R T ≤ Cardinal.mk I := by
    unfold T
    rw [adjoin_range_eq_range_aeval]
    exact (trdeg_le_of_surjective _ (aeval v : MvPolynomial I R →ₐ[R] A).rangeRestrict_surjective).trans_eq
      (by rw [trdeg_of_isDomain,Cardinal.lift_id])
  obtain ⟨f,hf⟩ := lift h hx
  let z : I → T := fun i ↦ ⟨v i,Algebra.subset_adjoin (mem_range_self i)⟩
  have ht : Function.Injective T.val := fun _ _ e ↦ Subtype.ext e
  refine ⟨f ∘ z, fun p ↦ ?_⟩
  change aeval (fun i ↦ T.val (z i)) p = 0 ↔ aeval (fun i ↦ f (z i)) p = 0
  rw [← comp_aeval,← comp_aeval,AlgHom.comp_apply,AlgHom.comp_apply,map_eq_zero_iff _ ht,map_eq_zero_iff _ hf]

end Weighted.Embed

end
