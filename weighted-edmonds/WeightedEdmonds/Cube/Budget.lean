import WeightedEdmonds.Cube.OpenMoves

/-!
# Finite choices for the two-stage search

A state consists of a numerical center and a free set for each observer.
A strict improvement needs only the score on a bounded enlargement and a
finite grid. All other scores and the common open conditions are preserved.
An optional domain constraint on the allowed centers is closed under the
specified grid translations. It can for instance express that a center has
coordinates in the chosen constant subfield.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table
open scoped Classical

structure State (Ω L α : Type) where
  center : Ω → L
  refs : α → Finset Ω

structure Plan (Ω L Γ k α ι : Type) [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [DecidableEq Ω] where
  n : ℕ
  hn : 1 ≤ n
  p : MvPolynomial Ω L
  hp : Bounded n p
  s : L
  hs : s ≠ 0
  a : α → Observer Ω L n
  large : ∀ j, (a j).large
  u : Valuation L Γ
  r : Data u k
  grid : Finset k
  lift : k → u.integer
  hl : Function.RightInverse lift r.red
  width : ℕ
  common : ι → Request Ω L Γ
  grid₁ : ∀ j, cost a + (a j).cost + fees common < grid.card
  allowed : (Ω → L) → Prop
  closed : ∀ b, allowed b → ∀ (D : Finset Ω) (z : D → k),
    (∀ i, z i ∈ grid) → allowed (after u D b (lift ∘ z))

namespace Plan

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [DecidableEq Ω] (P : Plan Ω L Γ k α ι)
    (x y z : State Ω L α)

def price (j : α) := (P.a j).score (x.refs j) x.center P.p P.s P.u

def enlarged (j : α) (D : Finset Ω) :=
  (P.a j).score (x.refs j ∪ D) x.center P.p P.s P.u

structure Legal : Prop where
  allowed : P.allowed x.center
  size : ∀ j, (x.refs j).card ≤ (P.a j).count
  good : Satisfied P.common x.center P.u

def Terminal : Prop :=
  ∀ D : Finset Ω, D.card ≤ P.width → Stopped P.a x.refs D x.center P.p P.s P.u

def Weak : Prop := ∀ j, P.price x j ≤ P.price y j

theorem Weak.trans (h : P.Weak x y) (g : P.Weak y z) : P.Weak x z :=
  fun j => (h j).trans (g j)

def Choose (D : Finset Ω) : Prop :=
  ∃ w : D → k, (∀ i, w i ∈ P.grid) ∧ y.center = after P.u D x.center (P.lift ∘ w)

/-- Every score and every center checked here is on the original set,
a single bounded enlargement or its sparse replacement. -/
structure Gain : Prop where
  before : P.Legal x
  after : P.Legal y
  weak : P.Weak x y
  choice : ∃ j : α, ∃ D : Finset Ω, D.card ≤ P.width ∧
    P.price x j < P.enlarged x j D ∧ P.enlarged x j D ≤ P.price y j ∧
    P.Choose x y (x.refs j ∪ D) ∧ y.refs j ⊆ x.refs j ∪ D ∧
    ∀ i, i ≠ j → y.refs i = x.refs i

theorem Gain.strict (h : P.Gain x y) : ∃ j, P.price x j < P.price y j := by
  obtain ⟨j,_,_,h₁,h₂,_⟩ := h.choice
  exact ⟨j,h₁.trans_le h₂⟩

variable [Fintype Ω] [Infinite k]

theorem improve_at (hx : P.Legal x) (j : α) (D : Finset Ω)
    (hD : D.card ≤ P.width) (hj : P.price x j < P.enlarged x j D) :
    ∃ y, P.Gain x y := by
  let S := x.refs j ∪ D
  obtain ⟨E,hE,hsize,w,hw,hgood,hkeep,hgain⟩ :=
    phase_one_grid P.r P.a x.refs S x.center P.p P.s P.hn P.hp P.hs P.grid P.lift P.hl j
      (all_maintain P.r _ _ S hx.good) (P.grid₁ j)
  let y : State Ω L α := ⟨after P.u S x.center (P.lift ∘ w),Function.update x.refs j E⟩
  have he : y.refs j = E := by simp [y]
  have hsame (i : α) (hi : i ≠ j) : y.refs i = x.refs i := Function.update_of_ne hi _ _
  have hnew : P.enlarged x j D ≤ P.price y j := by rw [price,he]; exact hgain
  have hl : P.Legal y := by
    refine ⟨P.closed _ hx.allowed S w hw,?_,hgood⟩
    intro i
    by_cases hi : i = j
    · rw [hi,he]
      exact hsize
    · rw [hsame _ hi]
      exact hx.size _
  have hm : P.Weak x y := by
    intro i
    by_cases hi : i = j
    · subst i
      exact hj.le.trans hnew
    · rw [price,price,hsame _ hi]
      exact hkeep i
  exact ⟨y,hx,hl,hm,j,D,hD,hj,hnew,⟨w,hw,rfl⟩,he ▸ hE,hsame⟩

theorem improve (hx : P.Legal x) (h : ¬ P.Terminal x) : ∃ y, P.Gain x y := by
  unfold Terminal Stopped at h
  push Not at h
  obtain ⟨D,hD,j,hj⟩ := h
  exact P.improve_at x hx j D hD hj

end Plan

end WeightedCube.Carrier

end

/-!
# Bounding the number of score improvements

The score values themselves need not be integers. A finite list of
possible scores per observation is sufficient. Their order statistics
increase at every restart, including after any number of center moves
with a fixed reference. No separation bound on the numerical scores is
needed.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open scoped Classical

variable {Ω L Γ k α ι β : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [DecidableEq Ω] (P : Plan Ω L Γ k α ι)

structure Prices where
  values : α → Finset Γ
  cover : ∀ x, P.Legal x → ∀ i, P.price x i ∈ values i

namespace Prices

variable {P} (H : P.Prices) (x y : State Ω L α)

def capacity := ∑ i, (H.values i).card

def below (i : α) := (H.values i).filter (fun g => g ≤ P.price x i)

def potential := ∑ i, (H.below x i).card

def budget := H.capacity - H.potential x

theorem bounded : H.potential x ≤ H.capacity :=
  Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _

theorem increase (hy : P.Legal y) (h : P.Weak x y) (hs : ∃ j, P.price x j < P.price y j) :
    H.potential x < H.potential y := by
  have hle (i : α) : H.below x i ⊆ H.below y i := by
    intro g hg
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨h₁,h₂.trans (h i)⟩
  apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hle i))
  obtain ⟨j,hj⟩ := hs
  refine ⟨j,Finset.mem_univ _,Finset.card_lt_card ⟨hle j,?_⟩⟩
  intro h'
  have hm : P.price y j ∈ H.below y j := Finset.mem_filter.mpr ⟨H.cover y hy j,le_rfl⟩
  exact hj.not_ge (Finset.mem_filter.mp (h' hm)).2

end Prices

end WeightedCube.Carrier.Plan

end

/-!
# From a terminal numerical search to the sparse comparison hypothesis

A terminal state has no better score on any permitted enlargement.
For every observer, specialization and the finite-degree criterion give
one-sided domination for arbitrary scalar tests on every small carrier.
This supplies the sparse field of the falling-precision argument.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table Weighted.Falling

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]

namespace Plan

variable (P : Plan Ω L Γ k α ι) (x : State Ω L α)

theorem terminal_union (h : P.Terminal x) (j : α) (R : Finset Ω) (hR : R.card ≤ P.width) :
    ∀ t, P.u P.s ≤ P.u t → ∀ f,
      (P.a j).scalar (x.refs j) x.center P.p t P.u f =
      (P.a j).scalar (x.refs j ∪ R) x.center P.p t P.u f := by
  have hz : moved P.u x.center 0 = x.center := by funext i; simp [moved]
  have he := move_hold P.u (P.a j).A (x.refs j) (x.refs j ∪ R) P.n x.center P.p 0 P.r
    (P.a j).v P.hn P.hp (P.large j) P.hs Finset.subset_union_left (fun _ _ => rfl)
    (by simp only [hz]; exact h R hR j)
  rw [hz] at he
  exact he

theorem terminal_observation (h : P.Terminal x) (j : α) (R : Finset Ω) (hR : R.card ≤ P.width)
    (t : L) (ht : P.u P.s ≤ P.u t) (f : MvPolynomial (Rows (P.a j).A P.n ⊕ (P.a j).A) L) :
    (P.a j).scalar R x.center P.p t P.u f ≤
      (P.a j).scalar (x.refs j) x.center P.p t P.u f := by
  rw [P.terminal_union x h j R hR _ ht f]
  let Y := samples (P.a j).A (x.refs j ∪ R) P.n x.center P.p
  have he : sub (limit P.u R) ∘ Y = samples (P.a j).A R P.n x.center P.p := by
    have hg : (sub (limit P.u R) : MvPolynomial Ω L → MvPolynomial Ω L) =
        Table.restrict (active R) := funext (sub_limit P.u R)
    rw [hg]
    exact restrict_samples _ _ R _ _ _ Finset.subset_union_right
  unfold Observer.scalar
  rw [← he]
  exact noisy_le _ _ _ _

/-- A choice of the observer for each needed label set, with common
sample scales and the scalar degree bounds used for propagation. -/
structure Assignment where
  idx : Finset Ω → α
  scale : ℕ → L
  degree : ℕ → ℕ
  scaleBound : ∀ q, P.u P.s ≤ P.u (scale q)
  limit : ℕ
  covers : ∀ A, A.card ≤ limit → (P.a (idx A)).A = A

namespace Assignment

variable {P} (U : P.Assignment)

def problem : Problem Ω L Γᵒᵈ where
  n := P.n
  p := P.p
  hp := P.hp
  b := x.center
  O := P.u.integer
  ν := Valued.ord P.u
  hν := order_compares P.u
  reference := x.refs ∘ U.idx
  scale := U.scale
  degree := U.degree

theorem from_observer (h : P.Terminal x) (A R : Finset Ω) (j : α)
    (ha : (P.a j).A = A) (hR : R.card ≤ P.width)
    (q : ℕ) (ht : P.u P.s ≤ P.u (U.scale q))
    (hj : j = U.idx A) : (U.problem x).OK A R q := by
  by_cases hq : 0 < q
  · rw [ok_iff P.u (U.problem x) rfl A R q hq]
    subst A
    intro f _
    change (P.a j).scalar R x.center P.p (U.scale q) P.u f ≤
      (P.a j).scalar (x.refs (U.idx (P.a j).A)) x.center P.p (U.scale q) P.u f
    rw [← hj]
    exact P.terminal_observation x h j R hR _ ht f
  · exact fun he => (hq he).elim

end Assignment
end Plan

end WeightedCube.Carrier

end

/-!
# The two local implications still needed by the search

A bounded numerical search proves all sparse tests automatically. The
remaining mathematical inputs are the nonexceptional advance and the
finite certificates for the second cube. This interface separates those
inputs from the numerical search.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table Weighted.Falling

variable {Ω L Γ k α ι γ : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]
    {D : Schema γ} [DecidableEq γ] [DecidableRel D.r]

structure Problem.Checks (X : Problem Ω L Γᵒᵈ) (S : Samples D Ω) : Prop where
  advance : ∀ j < D.depth, ∀ (T R : Finset Ω) q,
    T.card = D.k (j+1) → q+1 ≤ S.P → ¬ S.Bad T j (q+1) → X.OK T R q →
    (∀ Q ⊆ T, Q.card ≤ D.k j → X.OK Q R (q+1)) → X.OK T R (q+1)
  certificates : ∀ j < D.depth, ∀ (A T R : Finset Ω) q,
    A ⊆ R → T ⊆ R → A.card ≤ D.k j → T.card = D.k (j+1) → 0 < q → q ≤ S.P →
    X.OK T (R \ (T \ A)) q →
      Nonempty (Frame A T R X.n X.b X.p (X.scale q) (X.degree A.card) X.ν)

namespace Plan.Assignment

variable {P : Plan Ω L Γ k α ι} (U : P.Assignment) (x : State Ω L α)

theorem sparse (ht : P.Terminal x) (A R : Finset Ω)
    (ha : A.card ≤ U.limit) (hR : R.card ≤ P.width) (q : ℕ) :
    (U.problem x).OK A R q :=
  U.from_observer x ht A R _ (U.covers A ha) hR q (U.scaleBound q) rfl

theorem ready (ht : P.Terminal x) (S : Samples D Ω)
    (hl : D.k D.depth ≤ U.limit) (hc : (U.problem x).Checks S) :
    (U.problem x).Ready S P.width :=
  ⟨fun A R q hA hR _ => U.sparse x ht A R (hA.trans hl) hR q,
    hc.advance,hc.certificates⟩

end Plan.Assignment

end WeightedCube.Carrier

end

/-!
# Scalar tests as numerical requirements

An arbitrary polynomial in an observation tuple gives a request on the
center coordinates and its independent noises. The individual center
degree is at most n times the test degree, regardless of the number of
ambient labels. The identity below works with arbitrary, even nonintegral,
centers.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω L Γ I : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (A R : Finset Ω)
    (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L) (s : L)

theorem chart_rename (q : MvPolynomial Ω L) :
    atChart (I := I) R b (rename Sum.inl q) =
      rename Sum.inl (localize (active R) b q) := by
  induction q using MvPolynomial.induction_on with
  | C x => simp [atChart,localize]
  | add q z hq hz => rw [map_add,map_add,map_add,map_add,hq,hz]
  | mul_X q i hq =>
    rw [map_mul,map_mul,hq,map_mul,map_mul,rename_X]
    by_cases hi : i ∈ R <;> simp [atChart,localize,point,active,held,hi,fill]

variable [Fintype Ω]

theorem from_origin :
    localize (active R) b ∘ samples A Finset.univ n 0 p = samples A R n b p := by
  have hc : (localize (active R) b).comp C = C :=
    RingHom.ext (fun _ => eval₂Hom_C _ _ _)
  have he : (localize (active R) b ∘ point (active Finset.univ) 0) = point (active R) b := by
    funext i
    rw [Function.comp_apply,active_point]
    simp [localize]
  rw [map_samples,hc,he,samples]

def scalarPoly (f : MvPolynomial (Rows A n ⊕ A) L) :=
  aeval (noisy (samples A Finset.univ n 0 p) s) f

theorem scalarPoly_degree (hn : 1 ≤ n) (hp : Bounded n p)
    (f : MvPolynomial (Rows A n ⊕ A) L) :
    Bounded (n*f.totalDegree) (scalarPoly A n p s f) :=
  fun j => degree_at _ (noisy_degree _ _ hn (sample_degree _ _ _ _ _ hn hp) j) f le_rfl

theorem scalarPoly_eval (f : MvPolynomial (Rows A n ⊕ A) L) :
    atChart R b (scalarPoly A n p s f) = aeval (noisy (samples A R n b p) s) f := by
  have hc (x : L) : atChart (I := Rows A n ⊕ A) R b (C x) = C x := eval₂Hom_C _ _ _
  unfold scalarPoly
  induction f using MvPolynomial.induction_on with
  | C x => rw [aeval_C,aeval_C,MvPolynomial.algebraMap_eq,hc]
  | add f g h k => rw [map_add,map_add,map_add,h,k]
  | mul_X f i h =>
    have he := congrFun (from_origin A R n b p) i
    rw [Function.comp_apply] at he
    have hx : atChart R b (X (Sum.inr i) : MvPolynomial (Ω ⊕ (Rows A n ⊕ A)) L) =
        X (Sum.inr i) := by simp [atChart,localize,point,held,fill]
    rw [map_mul,map_mul,map_mul,h,aeval_X,aeval_X,noisy,noisy,map_add,chart_rename,
      he,map_mul,hc,hx]

variable (hn : 1 ≤ n) (hp : Bounded n p) (f : MvPolynomial (Rows A n ⊕ A) L)

def scalarRequest (hn : 1 ≤ n) (hp : Bounded n p) : Request Ω L Γ where
  I := Rows A n ⊕ A
  q := scalarPoly A n p s f
  d := n*f.totalDegree
  hq := scalarPoly_degree A n p s hn hp f
  threshold := norm u (aeval (noisy (samples A R n b p) s) f)
  assigned := R

theorem scalar_feasible : (scalarRequest u A R n b p s f hn hp).feasible b u := by
  change norm u _ ≤ norm u (atChart R b (scalarPoly A n p s f))
  rw [scalarPoly_eval]

theorem scalar_met (c : Ω → L) :
    (scalarRequest u A R n b p s f hn hp).met c u ↔
      norm u (aeval (noisy (samples A R n b p) s) f) ≤
      norm u (aeval (noisy (samples A ∅ n c p) s) f) := by
  change (norm u _ ≤ norm u (atChart ∅ c (scalarPoly A n p s f))) ↔ _
  rw [scalarPoly_eval]

theorem scalar_upper (c : Ω → L) :
    norm u (aeval (noisy (samples A ∅ n c p) s) f) ≤
    norm u (aeval (noisy (samples A R n c p) s) f) := by
  rw [← scalarPoly_eval,← scalarPoly_eval]
  exact chart_mono u _ _ _ _ (Finset.empty_subset _)

end WeightedCube.Carrier

end

/-!
# Imposing exact values of auxiliary tests

The list of tests may depend on the frozen reference state. There is no
degree restriction from the observer's scalar comparison. The individual
cost of the numerical open condition depends on the actual test degree.
After the search, specialization and stability give equality of the
numerical value and the frozen reference value for every test in the list.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open MvPolynomial Weighted.Gauss Table

variable {Ω L Γ k α ι β : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [DecidableEq Ω] (P : Plan Ω L Γ k α ι)

structure Auxiliary where
  i : α
  t : L
  scale : P.u P.s ≤ P.u t
  f : MvPolynomial (Rows (P.a i).A P.n ⊕ (P.a i).A) L

namespace Auxiliary

variable {P} (w : P.Auxiliary) [Fintype Ω] (a y : State Ω L α)

def matchesReference : Prop :=
  (P.a w.i).scalar ∅ y.center P.p w.t P.u w.f =
  (P.a w.i).scalar (a.refs w.i) a.center P.p w.t P.u w.f

end Auxiliary

variable [Fintype β]

structure ListOfTests (β : Type) [Fintype β] where
  tests : State Ω L α → β → P.Auxiliary
  small : ∀ j, (P.a j).count ≤ P.width
  enough : ∀ a, P.Legal a → P.Terminal a →
    cost P.a + (fees P.common + ∑ i, P.n * (tests a i).f.totalDegree) < P.grid.card

namespace ListOfTests

end ListOfTests

end WeightedCube.Carrier.Plan

end

/-!
# Counting values by dimension over the constants

In a valued field with a trivially valued subfield, nonzero elements of
distinct values are linearly independent over that subfield. It follows
that a finite-dimensional space can provide only as many nonzero values
as its dimension. This gives score lists without enumerating exponents.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Spectrum

open Module
open scoped Classical

variable {F L Γ I : Type} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation L Γ)
    (hc : ∀ a : F, a ≠ 0 → u (algebraMap F L a) = 1)

include hc in
theorem distinct_independent (x : I → L) (hn : ∀ i, x i ≠ 0)
    (hi : Function.Injective (u ∘ x)) : LinearIndependent F x := by
  apply linearIndependent_iff'.mpr
  intro s g he i hi'
  by_contra hne
  let v := fun j => u (g j • x j)
  have hval (j : I) (h : g j ≠ 0) : v j = u (x j) := by
    unfold v
    rw [Algebra.smul_def,u.map_mul,hc _ h,one_mul]
  have hpos : 0 < v i := by rw [hval _ hne]; exact u.pos_iff.mpr (hn i)
  obtain ⟨j,hj,hm⟩ := s.exists_max_image v ⟨i,hi'⟩
  have hjp : 0 < v j := hpos.trans_le (hm i hi')
  have hh : g j ≠ 0 := by
    intro hz
    simp [v,hz] at hjp
  have hlt (a : I) (ha : a ∈ s \ {j}) : v a < v j := by
    obtain ⟨ha,haj⟩ := Finset.mem_sdiff.mp ha
    apply lt_of_le_of_ne (hm a ha)
    intro hv
    by_cases h : g a = 0
    · have h0 : v a = 0 := by simp [v,h]
      exact hjp.ne' (hv.symm.trans h0)
    rw [hval _ h,hval _ hh] at hv
    exact haj (Finset.mem_singleton.mpr (hi hv))
  have hh' := u.map_sum_eq_of_lt (f := fun i => g i • x i) hj hlt
  rw [he,u.map_zero] at hh'
  exact hjp.ne hh'

include hc in
theorem value_set (V : Submodule F L) [Module.Finite F V] :
    ∃ S : Finset Γ, S.card ≤ finrank F V ∧
      ∀ x : L, x ∈ V → x ≠ 0 → u x ∈ S := by
  let T := {g : Γ | ∃ x : V, x.val ≠ 0 ∧ u x.val = g}
  choose x hx he using fun g : T => g.property
  have hi : Function.Injective (u ∘ fun g => (x g).val) := by
    intro i j h
    exact Subtype.ext ((he i).symm.trans (h.trans (he j)))
  have hl : LinearIndependent F x := by
    apply LinearIndependent.of_comp V.subtype
    exact distinct_independent u hc _ hx hi
  haveI : Finite T := hl.finite
  letI : Fintype T := Fintype.ofFinite _
  refine ⟨Finset.univ.image (Subtype.val : T → Γ),?_,?_⟩
  · exact Finset.card_image_le.trans (by simpa using hl.fintype_card_le_finrank)
  · intro z hz hne
    exact Finset.mem_image.mpr ⟨⟨_,⟨⟨z,hz⟩,hne,rfl⟩⟩,Finset.mem_univ _,rfl⟩

end WeightedCube.Carrier.Spectrum

end

/-!
# Finite coefficient spaces and products

The generators can be arbitrary elements of the valued field, including
Laurent monomials at widely separated exponents. Products of d generators
span the level-d space. Including the unit makes the spaces increasing.
The general filtration interface also permits sharper dimension bounds.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Spectrum

open Module
open scoped Classical

structure Levels (F L : Type) [Field F] [Field L] [Algebra F L] where
  space : ℕ → Submodule F L
  one : (1 : L) ∈ space 0
  mono : Monotone space
  mul : ∀ {i j : ℕ} {x y : L}, x ∈ space i → y ∈ space j → x*y ∈ space (i+j)
  finite : ∀ d, Module.Finite F (space d)

variable (F : Type) {L J : Type} [Field F] [Field L] [Algebra F L] (g : J → L)

def word (d : ℕ) (w : Fin d → J) : L := ∏ i, g (w i)

def words (d : ℕ) := Submodule.span F (Set.range (word g d))

theorem words_mul {i j : ℕ} {x y : L} (hx : x ∈ words F g i) (hy : y ∈ words F g j) :
    x*y ∈ words F g (i+j) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul a y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem y hy =>
      obtain ⟨w,rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨Fin.append v w,?_⟩
      simp only [word,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem generator (i : J) : g i ∈ words F g 1 := by
  apply Submodule.subset_span
  exact ⟨fun _ => i,by simp [word]⟩

variable (h : ∃ i, g i = 1)

include h in
theorem constant_word (d : ℕ) : (1 : L) ∈ words F g d := by
  obtain ⟨i,hi⟩ := h
  apply Submodule.subset_span
  exact ⟨fun _ => i,by simp [word,hi]⟩

include h in
theorem words_mono : Monotone (words F g) := by
  intro i j hij x hx
  have hh := words_mul F g hx (constant_word F g h (j-i))
  rwa [Nat.add_sub_of_le hij,mul_one] at hh

variable [Fintype J]

def generated : Levels F L where
  space := words F g
  one := constant_word F g h _
  mono := words_mono F g h
  mul := words_mul F g
  finite _ := Module.Finite.span_of_finite F (Set.finite_range _)

end WeightedCube.Carrier.Spectrum

end

/-!
# Coefficient-space bounds for noisy test rows

A polynomial is at level d when all of its coefficients belong to the
d-th filtered space. In particular evaluating a test with constant
coefficients and degree B at level-one inputs gives a level-B polynomial.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Spectrum.Levels

open MvPolynomial
open scoped Classical

variable {F L I J U : Type} [Field F] [Field L] [Algebra F L] (V : Levels F L)
    {m n : ℕ} {p q : MvPolynomial U L}

def Contains (n : ℕ) (p : MvPolynomial U L) : Prop := ∀ e, coeff e p ∈ V.space n

theorem of_base (a : F) : algebraMap F L a ∈ V.space 0 := by
  simpa [Algebra.smul_def] using (V.space 0).smul_mem a V.one

theorem of_int (z : ℤ) : (z : L) ∈ V.space 0 := by
  simpa using V.of_base (z : F)

theorem constant {a : L} (h : a ∈ V.space n) : V.Contains n (C a : MvPolynomial U L) := by
  intro e
  rw [coeff_C]
  split
  · exact h
  · exact Submodule.zero_mem _

theorem atom (i : U) : V.Contains 0 (X i : MvPolynomial U L) := by
  intro e
  rw [coeff_X']
  split
  · exact V.one
  · exact Submodule.zero_mem _

theorem unit : V.Contains 0 (1 : MvPolynomial U L) := by
  simpa using V.constant (U := U) V.one

theorem zero : V.Contains n (0 : MvPolynomial U L) := by
  intro e
  rw [coeff_zero]
  exact Submodule.zero_mem _

theorem sum (s : Finset J) (g : J → MvPolynomial U L)
    (h : ∀ i ∈ s, V.Contains n (g i)) : V.Contains n (∑ i ∈ s, g i) := by
  intro e
  rw [coeff_sum]
  exact Submodule.sum_mem _ (fun i hi => h i hi e)

variable {V}

theorem Contains.mono (h : V.Contains m p) (hle : m ≤ n) : V.Contains n p :=
  fun e => V.mono hle (h e)

theorem Contains.add (h : V.Contains n p) (g : V.Contains n q) : V.Contains n (p+q) := by
  intro e
  rw [coeff_add]
  exact Submodule.add_mem _ (h e) (g e)

theorem Contains.mul (h : V.Contains m p) (g : V.Contains n q) : V.Contains (m+n) (p*q) := by
  intro e
  rw [coeff_mul]
  exact Submodule.sum_mem _ (fun ij _ => V.mul (h ij.1) (g ij.2))

theorem Contains.pow (h : V.Contains m p) (i : ℕ) : V.Contains (i*m) (p^i) := by
  induction i with
  | zero => rw [pow_zero,zero_mul]; exact V.unit
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

variable (V)

theorem product (s : Finset J) (d : J → ℕ) (g : J → MvPolynomial U L)
    (h : ∀ i, V.Contains (d i) (g i)) :
    V.Contains (∑ i ∈ s, d i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact V.unit
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

theorem evaluate (g : I → MvPolynomial U L) (hg : ∀ i, V.Contains m (g i))
    (f : MvPolynomial I L) (hf : V.Contains n f) {B : ℕ} (hd : f.totalDegree ≤ B) :
    V.Contains (n+B*m) (aeval g f) := by
  conv_rhs => rw [f.as_sum,map_sum]
  apply V.sum
  intro e he
  rw [aeval_monomial,MvPolynomial.algebraMap_eq]
  have hs : ∑ i ∈ e.support, e i ≤ B := (le_totalDegree he).trans hd
  have hp := V.product e.support (fun i => e i*m) (fun i => g i ^ e i)
    (fun i => (hg i).pow _)
  rw [← Finset.sum_mul] at hp
  exact (V.constant (hf e)).mul (hp.mono (Nat.mul_le_mul_right m hs))

theorem rename_vars (g : U → I) (p : MvPolynomial U L) (hp : V.Contains n p) :
    V.Contains n (rename g p) := by
  have h := V.evaluate (X ∘ g) (fun _ => V.atom _) p hp le_rfl
  rw [Nat.mul_zero,Nat.add_zero] at h
  exact h

end WeightedCube.Carrier.Spectrum.Levels

end

/-!
# One filtered space contains a witness of every possible score

With h test rows of degree at most B, the full minors belong to level
hB. This is also sufficient for an inexact tuple, once a level-one
representative is known modulo the noise scale.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Spectrum.Levels

open MvPolynomial Weighted.Gauss Module
open scoped Classical

variable {F L Γ I J U : Type} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (V : Levels F L) {B : ℕ}

theorem prod_mem (s : Finset J) (g : J → L) (h : ∀ i, g i ∈ V.space B) :
    (∏ i ∈ s, g i) ∈ V.space (s.card*B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.card_empty,zero_mul]; exact V.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact V.mul (h i) ih

theorem with_noise (Y : I → MvPolynomial U L) {s : L} (hs : s ∈ V.space 1)
    (hY : ∀ i, V.Contains 1 (Y i)) (i : I) : V.Contains 1 (noisy Y s i) :=
  (V.rename_vars _ _ (hY i)).add ((V.constant hs).mul (V.atom _))

theorem row (Y : I → MvPolynomial U L) {s : L} (hs : s ∈ V.space 1)
    (hY : ∀ i, V.Contains 1 (Y i))
    (f : MvPolynomial I L) (hf : V.Contains 0 f) (hd : f.totalDegree ≤ B) :
    V.Contains B (aeval (noisy Y s) f) := by
  simpa only [mul_one,zero_add] using V.evaluate _ (V.with_noise _ hs hY) f hf hd

variable [Fintype J] [DecidableEq J]

theorem det_mem (M : Matrix J J L) (h : ∀ i j, M i j ∈ V.space B) :
    M.det ∈ V.space (Fintype.card J * B) := by
  rw [Matrix.det_apply']
  apply Submodule.sum_mem
  intro σ _
  have hm (z : ℤ) : (z : L)*(∏ i, M (σ i) i) ∈ V.space (Fintype.card J * B) := by
    simpa only [zero_add,Finset.card_univ] using
      V.mul (V.of_int z) (V.prod_mem Finset.univ _ fun i => h (σ i) i)
  exact hm _

variable (u : Valuation L Γ) (b : Basis J L (restrictTotalDegree I L B))

theorem score_member (Y : I → MvPolynomial U L) {s : L} (hs : s ≠ 0) (hs₁ : s ∈ V.space 1)
    (hb : ∀ j, V.Contains 0 (b j).val) (hY : ∀ i, V.Contains 1 (Y i)) :
    ∃ z ∈ V.space (Fintype.card J * B), z ≠ 0 ∧ measure u b (noisy Y s) = u z := by
  obtain ⟨e,hz,he⟩ := attain_minor u b Y hs
  refine ⟨_,?_,hz,he⟩
  apply V.det_mem
  intro i j
  exact V.row Y hs₁ hY (b i).val (hb i)
    ((mem_restrictTotalDegree _ _ _).mp (b i).property) (e j)

theorem score_lift (Y Z : I → MvPolynomial U L) {s : L} (hs : s ≠ 0) (hs₁ : s ∈ V.space 1)
    (hb : ∀ j, V.Contains 0 (b j).val) (hZ : ∀ i, V.Contains 1 (Z i))
    (h : ∀ i, norm u (Z i - Y i) ≤ u s) :
    ∃ z ∈ V.space (Fintype.card J * B), z ≠ 0 ∧ measure u b (noisy Y s) = u z := by
  rw [measure_lift Y Z b hs h]
  exact V.score_member u b Z hs hs₁ hb hZ

end WeightedCube.Carrier.Spectrum.Levels

end
