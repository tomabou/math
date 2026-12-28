import WeightedEdmonds.Cube.Lists
import WeightedEdmonds.Local.FiniteSets

/-!
# The projected part of the retained list

Each scalar polynomial of the second group depends only on the
frozen state. Its reduction in the large chart is the literal
renaming of its reduction in the restricted chart.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n) (T : Finset Ω) (hT : T.card ≤ U.limit)
    (q m : ℕ)

def partIndex (T : Finset Ω) (m : ℕ) :=
  {A : Finset Ω // A ⊆ T ∧ A.card ≤ m}

instance : Fintype (partIndex T m) := by
  unfold partIndex
  infer_instance

def parts (x : State Ω L α) (hx : P.Legal x) (T : Finset Ω)
    (hT : T.card ≤ U.limit) (q m : ℕ) :
    Set (MvPolynomial (Entry (n := P.n) T) L) :=
  range (fun j : (A : partIndex T m) × U.Tests A.val ↦
    rename (inclusion j.1.val T P.n j.1.property.1)
      ((M.window x hx j.1.val ((Finset.card_le_card j.1.property.1).trans hT) q).goal j.2))

theorem part_iff {p} : p ∈ M.parts x h.frozen T hT q m ↔
    ∃ (A : Finset Ω) (ha : A ⊆ T), A.card ≤ m ∧
      ∃ i, (M.liftedRow h T hT q A ha i).val = p := by
  constructor
  · rintro ⟨⟨A,i⟩,rfl⟩
    exact ⟨A.val,A.property.1,A.property.2,i,rfl⟩
  · rintro ⟨A,ha,hm,i,rfl⟩
    exact ⟨⟨⟨A,ha,hm⟩,i⟩,rfl⟩

variable (hd : Monotone U.degree)

def projectedTests (hd : Monotone U.degree) :
    Weighted.Gauss.Kept P.r (U.obs x T) (M.scale q) D.y (U.degree T.card) where
  base := M.parts x h.frozen T hT q m
  finite := finite_range _
  degree := by
    intro p hp
    obtain ⟨A,ha,_,i,rfl⟩ := (M.part_iff h T hT q m).mp hp
    exact M.lifted_degree h T hT q A ha hd i
  hom := by
    intro p hp
    obtain ⟨A,ha,_,i,rfl⟩ := (M.part_iff h T hT q m).mp hp
    let c := M.subchart x h.frozen h.first B.small A T ha hT q
    refine ⟨(M.liftedRow h T hT q A ha i).property,amount flag
      ((M.window x h.frozen A ((Finset.card_le_card ha).trans hT) q).col i),?_⟩
    unfold Data.view
    rw [M.lifted_read h D T hT q A ha i]
    exact (c.pure P.r D.y i).rename_isHomogeneous

theorem second_mem :
    M.second h D T hT q m ⊆ range (M.projectedTests h D T hT q m hd).polys := by
  rintro _ ⟨A,ha,hm,i,rfl⟩
  have h0 := (M.part_iff h T hT q m).mpr ⟨A,ha,hm,i,rfl⟩
  rw [← M.lifted_read h D T hT q A ha i]
  exact (M.projectedTests h D T hT q m hd).has h0 (M.liftedRow h T hT q A ha i).property

theorem projected_bound (R : Finset Ω)
    (sub : ∀ A ⊆ T, A.card ≤ m → U.dominates x y A R (M.scale q)) :
    ∀ f ∈ (M.projectedTests h D T hT q m hd).base,
      P.r.test (noisy (samples T R P.n y.center P.p) (M.scale q)) f ≤ 1 := by
  intro f hf
  obtain ⟨A,ha,hm,i,rfl⟩ := (M.part_iff h T hT q m).mp hf
  exact M.lifted_bound h T hT q A ha R (sub A ha hm) i

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Joining the three groups on the concrete carrier profile

The scalar hypotheses no longer concern arbitrary translation spaces.
They are numerical tests at the center, visible projected rows of
smaller tuples, and actual bounded third-group coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n) (T : Finset Ω) (hT : T.card ≤ U.limit)
    (q m : ℕ)

open Weighted.Hasse Weighted.Advance

variable (hd : Monotone U.degree)
    (C : Weighted.Gauss.Kept P.r (U.obs x T) (M.scale q) D.y (U.degree T.card))

def together :=
  (((M.window x h.frozen T hT q).initial P.r D.y).join
    (M.projectedTests h D T hT q m hd)).join C

theorem together_bound (R : Finset Ω)
    (left : U.dominates x y T R (M.window x h.frozen T hT q).left)
    (sub : ∀ A ⊆ T, A.card ≤ m → U.dominates x y A R (M.scale q))
    (bound : ∀ p ∈ C.base, P.r.test (noisy (samples T R P.n y.center P.p) (M.scale q)) p ≤ 1) :
    ∀ p ∈ (M.together h D T hT q m hd C).base,
      P.r.test (noisy (samples T R P.n y.center P.p) (M.scale q)) p ≤ 1 := by
  let w := M.window x h.frozen T hT q
  let A := w.initial P.r D.y
  let F := M.projectedTests h D T hT q m hd
  exact (A.join F).join_bound C (A.join_bound F (w.first_bound P.r left)
    (M.projected_bound h D T hT q m hd R sub)) bound

def Watch : Prop :=
  Guards P.u (P.r.test (noisy (U.obs x T) (M.scale q)))
    (fun i : (M.together h D T hT q m hd C).all ↦ i.val)
    (M.window x h.frozen T hT q).goal
    (P.r.test (noisy (samples T ∅ P.n y.center P.p) (M.scale q)))

variable [IsAlgClosed H] [Algebra k H] [IsScalarTower k E H]
    {s : ℕ} {I : Type} {G : M.BlockTests (x := x) s I T q}

theorem advance
    (deg : Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) T)) P.n ≤ U.degree T.card)
    (third : WSlope.High.Third (G.family D.y) ⊆ range C.polys)
    (watch : M.Watch h D T hT q m hd C)
    (R : Finset Ω)
    (left : U.dominates x y T R (M.window x h.frozen T hT q).left)
    (sub : ∀ A ⊆ T, A.card ≤ m → U.dominates x y A R (M.scale q))
    (bound : ∀ p ∈ C.base, P.r.test (noisy (samples T R P.n y.center P.p) (M.scale q)) p ≤ 1)
    (hp : M.Preserved h D s T hT q m G) : U.dominates x y T R (M.scale q) := by
  letI := Slot.order T P.n
  let w := M.window x h.frozen T hT q
  let A := w.initial P.r D.y
  let F := M.projectedTests h D T hT q m hd
  let J := (A.join F).join C
  have hi : M.second h D T hT q m ⊆ range J.polys :=
    (M.second_mem h D T hT q m hd).trans
      ((A.join_right F).trans ((A.join F).join_left C))
  have hh : WSlope.High.Third (G.family D.y) ⊆ range J.polys :=
    third.trans ((A.join F).join_right C)
  have hpos := hp (range J.polys) J.rows.closed J.rows.graded hi hh
  have hy : AlgebraicIndependent k D.y :=
    (D.free T).comp Sum.inl Sum.inl_injective
  have hr : 1 ≤ Fintype.card (Entry (n := P.n) T) := by
    rw [entry_card]
    exact le_trans (pow_pos (Nat.succ_pos _) _) (Nat.le_add_right _ _)
  exact w.propagate J hy (D.noise T) hr P.hn deg (U.degree_of_obs x T)
    (fun _ hm ↦ Or.inl (Or.inl hm)) hpos
    (M.together_bound h D T hT q m hd C R left sub bound)
    (P.r.test (noisy (samples T ∅ P.n y.center P.p) (M.scale q)))
    (fun p ↦ scalar_upper P.u T R P.n P.p (M.scale q) p y.center) watch

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# The comparison implication using only numerical guards

The global block family is selected at the frozen state. The comparison
state only has to match auxiliary measurements at its numerical center.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n) (T : Finset Ω) (hT : T.card ≤ U.limit)
    (q m : ℕ)

open Weighted.Advance WSlope.High

variable {F : Type} [Field F] [Algebra F L] (base : P.ConstantData F)
    [IsAlgClosed H] [Algebra k H] [IsScalarTower k E H]
    (s : ℕ) (hd : Monotone U.degree)

def Watched : Prop :=
  ∀ (T : Finset Ω) (hT : T.card ≤ U.limit) (q : ℕ), q < M.count →
    ∃ (I : Type) (_ : Finite I) (Q : GlobalTests s I P.r T x.center P.p P.n
        (M.scale q) (U.degree T.card)),
      Q.GoodCenter ∧ ∃ hv : Q.Interior,
        ∀ m < T.card, M.Watch h D T hT q m hd (Q.kept P.hp (x.refs (U.idx T)) D.y hv)

include base in
theorem transfer_of_watched
    (degrees : ∀ T : Finset Ω, T.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) T)) P.n ≤ U.degree T.card)
    (ha : M.Watched h D s hd) :
    M.ListTransfer h D s := by
  have hh : ∀ i, P.u (y.center i - x.center i) ≤ 1 :=
    fun i ↦ P.u.integer.sub_mem (base.center_bound h.last i) (base.center_bound h.frozen i)
  intro T hT q hq
  obtain ⟨I,hi,Q,hgood,hv,watch⟩ := ha T hT q hq
  have hy : AlgebraicIndependent k D.y := (D.free T).comp Sum.inl Sum.inl_injective
  refine ⟨I,Q.atChart P.hp (x.refs (U.idx T)),Q.detects P.hp _ hgood hy,?_⟩
  intro m hm R left sub hp
  exact M.advance h D T hT q m hd (Q.kept P.hp _ D.y hv) (degrees T hT)
    (Q.third P.hp _ D.y hv) (watch m hm) R left sub (Q.bound_at P.hp R y.center hh) hp

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Bounded enumeration of the displaced block tests

Only the exponent box of side dB+1 matters. Each nonzero scalar lift
comes from a label, a displacement subset and an exponent in this box.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Count

theorem rangeSize {X Y : Type} [Fintype X] (f : X → Y) :
    (Set.range f).ncard ≤ Fintype.card X := by
  classical
  letI := (Set.finite_range f).fintype
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_range_le f

end Weighted.Count

namespace WSlope.High

open Global Param MvPolynomial Set
open scoped Classical

variable {s d B : ℕ} {μ I K : Type} [Fintype μ] [DecidableEq μ] [Field K]

theorem external_degree (e : Block s μ) (T : Finset μ) (a : Local s d) (j : μ) :
    degreeOf j (externalRows e T
      (fun i => X (Sum.inl i) : Exponents μ d → MvPolynomial (Observation μ d) K) a) ≤ d := by
  apply degreeOf_le_iff.mpr
  intro m hm
  apply (box_range (d := d) m).mp _ j
  by_contra h
  apply mem_support_iff.mp hm
  exact pack_other _ _ _ h

theorem raw_outer (e : Block s μ) (T : Finset μ) (f : Test (Local s d) K)
    (hf : f.totalDegree ≤ B) (j : μ) :
    degreeOf j (raw e T f) ≤ d*B := by
  conv_lhs => rw [as_sum f]
  rw [map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le_iff.mpr
  intro a ha
  rw [raw,eval₂Hom_monomial,RingHom.comp_apply]
  apply (degreeOf_C_mul_le _ _ _).trans
  unfold Finsupp.prod
  apply (degreeOf_prod_le _ _ _).trans
  have hsize : ∑ i ∈ a.support, a i ≤ B := (Finset.sup_le_iff.mp hf) a ha
  refine le_trans (Finset.sum_le_sum fun i _ ↦
    (degreeOf_pow_le j _ (a i)).trans (Nat.mul_le_mul_left _ (external_degree e T i j))) ?_
  rw [← Finset.sum_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hsize

def rawCap (μ : Type) [Fintype μ] [DecidableEq μ] (s d B n : ℕ) :=
  Fintype.card (Block s μ) * (Fintype.card (Finset μ) * (n * (d*B+1)^Fintype.card μ)) + 1

variable [Finite I] (q : Block s μ → I → Test (Local s d) K)

theorem raw_size (hb : ∀ e i, (q e i).totalDegree ≤ B)
    {n : ℕ} (hn : Nat.card I ≤ n) :
    (rawSet q).ncard ≤ rawCap μ s d B n := by
  letI := Fintype.ofFinite I
  let A := Block s μ × Finset μ × I × Exponents μ (d*B)
  let test (p : A) := coeff (box μ (d*B) p.2.2.2) (raw p.1 p.2.1 (q p.1 p.2.2.1))
  have h : rawSet q ⊆ insert 0 (range test) := by
    rintro _ ⟨e,T,i,m,rfl⟩
    by_cases hz : coeff m (raw e T (q e i)) = 0
    · exact Or.inl hz
    have hb' : ∀ j, m j ≤ d*B := fun j ↦
      degreeOf_le_iff.mp (raw_outer e T (q e i) (hb e i) j) m (mem_support_iff.mpr hz)
    obtain ⟨x,rfl⟩ := (box_range m).mpr hb'
    exact Or.inr ⟨(e,T,i,x),rfl⟩
  refine (ncard_le_ncard h ((finite_range _).insert _)).trans
    ((ncard_insert_le _ _).trans (Nat.add_le_add ?_ le_rfl))
  apply (Weighted.Count.rangeSize test).trans
  unfold A
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,box_card]
  rw [Nat.card_eq_fintype_card] at hn
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn))

end WSlope.High

end

/-!
# A pool of scalar polynomials determined at the frozen state

The number of tests, their degree, and all of their coefficients can be
fixed without any knowledge of the comparison center or the independent
indeterminates used in the proof.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {x : State Ω L α} (hx : P.Legal x)
    (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    {s : ℕ} {I : Type} [Finite I]

open WSlope.High Weighted.Advance

variable (Q : GlobalTests s I P.r T x.center P.p P.n (M.scale q) (U.degree T.card))

def pool : Set (MvPolynomial (Entry (n := P.n) T) L) :=
  (M.window x hx T hT q).first ∪ M.parts x hx T hT q m ∪ Q.base

theorem pool_finite : (M.pool hx T hT q m Q).Finite :=
  ((M.window x hx T hT q).first_finite.union (finite_range _)).union (rawSet_finite _)

omit [Finite I] in
theorem pool_degree (hd : Monotone U.degree) :
    ∀ p ∈ M.pool hx T hT q m Q, p.totalDegree ≤ U.degree T.card := by
  intro p h
  rcases h with (h|h)|h
  · exact (M.window x hx T hT q).first_degree p h
  · obtain ⟨⟨A,i⟩,rfl⟩ := h
    let ha := Finset.card_le_card A.property.1
    let w := M.window x hx A.val (ha.trans hT) q
    have h0 : (w.goal i).totalDegree ≤ U.degree A.val.card :=
      (mem_restrictTotalDegree ..).mp (frame _ _ w.col (M.scale q) i).property
    exact (totalDegree_rename_le _ _).trans (h0.trans (hd ha))
  · exact rawSet_degree _ Q.degree _ h

def poolCap (U : P.Assignment) (T : Finset Ω) (m s n : ℕ) :=
  Fintype.card (U.Tests T) +
    Fintype.card ((A : partIndex T m) × U.Tests A.val) +
    rawCap T s P.n (U.degree T.card) n

theorem pool_bound {n : ℕ} (hn : Nat.card I ≤ n) :
    (M.pool hx T hT q m Q).ncard ≤ poolCap U T m s n := by
  apply (ncard_union_le _ _).trans
  refine Nat.add_le_add ((ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    (raw_size _ Q.degree hn)
  · let w := M.window x hx T hT q
    exact (ncard_le_ncard (show w.first ⊆ range w.goal from
      fun _ ⟨i,_,h⟩ ↦ ⟨i,h⟩) (finite_range _)).trans (Weighted.Count.rangeSize _)
  · exact Weighted.Count.rangeSize _

abbrev closedPool := {p | Derived (M.scale q) (M.pool hx T hT q m Q) p}

def localCap (U : P.Assignment) (T : Finset Ω) (m s n : ℕ) :=
  Derived.cap (Fintype.card (Entry (n := P.n) T)) (U.degree T.card) (poolCap U T m s n)

theorem closed_bound (hd : Monotone U.degree) {n : ℕ} (hn : Nat.card I ≤ n) :
    (M.closedPool hx T hT q m Q).ncard ≤ localCap U T m s n := by
  apply (Derived.bound _ (M.pool_finite hx T hT q m Q) (M.pool_degree hx T hT q m Q hd)).trans
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (M.pool_bound hx T hT q m Q hn) le_rfl)

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Numerical guards of a fixed affordable length
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Advance

open MvPolynomial

def slots (r k n : ℕ) := k + k * n^r

variable {K I Γ J L : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) (v : Valuation (MvPolynomial I K) Γ)
    (F : L → MvPolynomial I K) (H : J → MvPolynomial I K)
    [Fintype I] [Fintype J] [Finite L] {B n : ℕ}

theorem frozen (hv : ∀ j, v (H j) = 1)
    (hf : ∀ i, (F i).totalDegree ≤ B) (hh : ∀ j, (H j).totalDegree ≤ B)
    (hn : Nat.card L ≤ n) :
    ∃ S : Fin (slots (Fintype.card I) (Fintype.card J) n) → MvPolynomial I K,
      (∀ i, (S i).totalDegree ≤ guardCap (Fintype.card I) B) ∧
      ∀ W : Valuation (MvPolynomial I K) Γ, (∀ i, W (S i) = v (S i)) → Guards u v F H W := by
  classical
  letI := Fintype.ofFinite L
  let N := slots (Fintype.card I) (Fintype.card J) n
  have card : Fintype.card (Label I J L) ≤ Fintype.card (Fin N) := by
    rw [length,Fintype.card_fin]
    rw [Nat.card_eq_fintype_card] at hn
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  obtain ⟨S,hs,hd,ho⟩ := bounded_guards u v F H hv hf hh
  let Z := Function.extend e S (fun _ ↦ 0)
  have he : ∀ i, Z (e i) = S i := e.injective.extend_apply _ _
  refine ⟨Z,?_,?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [he]
      exact hd i
    · rw [show Z j = 0 from Function.extend_apply' _ _ _ h, totalDegree_zero]
      exact Nat.zero_le _
  · intro W hw
    apply ho
    intro i
    have hi := hw (e i)
    rw [he,hs] at hi
    exact hi

end Weighted.Advance

namespace WeightedCube.Carrier.Plan

open MvPolynomial Weighted.Gauss Slot

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] {P : Plan Ω L Γ k α ι}

/-- Match the observer type after identifying its set of labels. -/
theorem attach (i : α) (T : Finset Ω) (e : (P.a i).A = T)
    (t : L) (ht : P.u P.s ≤ P.u t) (p : MvPolynomial (Entry (n := P.n) T) L) :
    ∃ z : P.Auxiliary, z.f.totalDegree ≤ p.totalDegree ∧
      ∀ a y, z.matchesReference a y →
        P.r.test (noisy (samples T ∅ P.n y.center P.p) t) p =
        P.r.test (noisy (samples T (a.refs i) P.n a.center P.p) t) p := by
  subst T
  exact ⟨⟨i,t,ht,p⟩,le_rfl,fun _ _ h ↦ h⟩

end WeightedCube.Carrier.Plan

end

/-!
# Constructing a block of the auxiliary list

All tests are selected at the frozen state. They apply simultaneously
over every choice of the algebraically independent variables and every
comparison reached by any agenda using them.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {x : State Ω L α} (hx : P.Legal x)
    (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    {s : ℕ} {I : Type} [Finite I]

open WSlope.High Weighted.Advance

variable (Q : GlobalTests s I P.r T x.center P.p P.n (M.scale q) (U.degree T.card))

def passesCap (U : P.Assignment) (T : Finset Ω) (m s n : ℕ) :=
  slots (Fintype.card (Entry (n := P.n) T)) (Fintype.card (U.Tests T)) (localCap U T m s n)

def price (U : P.Assignment) (T : Finset Ω) :=
  guardCap (Fintype.card (Entry (n := P.n) T)) (U.degree T.card)

theorem priced_block (hd : Monotone U.degree) {n : ℕ} (hn : Nat.card I ≤ n) :
    ∃ Z : Fin (passesCap U T m s n) → P.Auxiliary,
      (∀ i, (Z i).f.totalDegree ≤ price U T) ∧
      ∀ y, (∀ i, (Z i).matchesReference x y) →
      Guards P.u (P.r.test (noisy (U.obs x T) (M.scale q)))
        (fun i : M.closedPool hx T hT q m Q ↦ i.val)
        (M.window x hx T hT q).goal
        (P.r.test (noisy (samples T ∅ P.n y.center P.p) (M.scale q))) := by
  let w := M.window x hx T hT q
  have hdeg := M.pool_degree hx T hT q m Q hd
  letI : Fintype (M.closedPool hx T hT q m Q) :=
    (Derived.finite _ (M.pool_finite hx T hT q m Q) hdeg).fintype
  have hcard := M.closed_bound hx T hT q m Q hd hn
  rw [← Nat.card_coe_set_eq] at hcard
  obtain ⟨S,hS,keep⟩ := Weighted.Advance.frozen P.u
    (P.r.test (noisy (U.obs x T) (M.scale q)))
    (fun i : M.closedPool hx T hT q m Q ↦ i.val) w.goal
    (frame_unit _ _ _ w.ne w.win)
    (fun i ↦ Derived.degree i.property hdeg)
    (fun i ↦ (mem_restrictTotalDegree ..).mp (frame _ _ w.col (M.scale q) i).property) hcard
  choose Z he hg using fun i ↦ Plan.attach (P := P) (U.idx T) T (U.covers T hT)
    (M.scale q) (U.scaleBound _) (S i)
  exact ⟨Z,fun i ↦ (he i).trans (hS i),fun y hy ↦ keep _ (fun i ↦ hg i x y (hy i))⟩

include hx in
theorem one_block (hd : Monotone U.degree) {n : ℕ} (hn : Nat.card I ≤ n) (hv : Q.Interior) :
    ∃ Z : Fin (passesCap U T m s n) → P.Auxiliary,
      (∀ i, (Z i).f.totalDegree ≤ price U T) ∧
      ∀ y, (∀ i, (Z i).matchesReference x y) →
      ∀ {β : Type} [Fintype β] {B : P.ListOfTests β} (h : ComparisonPoints B x y)
        {E H : Type} [Field E] [Field H] [Algebra k E] [Algebra E H]
        (D : Independent Ω k E H P.n),
        M.Watch h D T hT q m hd (Q.kept P.hp (x.refs (U.idx T)) D.y hv) := by
  obtain ⟨Z,hl,hg⟩ := M.priced_block hx T hT q m Q hd hn
  exact ⟨Z,hl,fun y hy _ _ _ _ _ _ _ _ _ _ _ ↦ hg y hy⟩

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# The entire frozen family for the propagation argument

All choices are made after the last improving move and before the
comparison state is constructed. No residue variable or extension
field appears in any numerical charge.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    (s n : ℕ) (hd : Monotone U.degree)

open WSlope.High Weighted.Advance

abbrev CarrierSet (U : P.Assignment) := {T : Finset Ω // T.card ≤ U.limit}

abbrev Stack (p : ℕ) (U : P.Assignment) (s n : ℕ) :=
  (T : CarrierSet U) × Fin p ×
    ((m : Fin T.val.card) × Fin (passesCap U T.val m.val s n))

def stackPrice {p : ℕ} {s n : ℕ} {U : P.Assignment} (i : Stack p U s n) := price U i.1.val

def Prepared : Prop :=
  ∀ x, P.Legal x → P.Terminal x →
    ∀ T : Finset Ω, T.card ≤ U.limit → ∀ q < M.count,
    ∃ (I : Type) (_ : Finite I) (Q : GlobalTests s I P.r T x.center P.p P.n
        (M.scale q) (U.degree T.card)),
      Nat.card I ≤ n ∧ Q.GoodCenter ∧ Q.Interior

variable (x : State Ω L α)

def Stacked (Z : Stack M.count U s n → P.Auxiliary) : Prop :=
  (∀ i, (Z i).f.totalDegree ≤ stackPrice i) ∧
  ∀ y, (∀ i, (Z i).matchesReference x y) →
  ∀ {β : Type} [Fintype β] {B : P.ListOfTests β} (h : ComparisonPoints B x y)
    {E H : Type} [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n), M.Watched h D s hd

theorem stack (hp : M.Prepared s n) (hx : P.Legal x) (ht : P.Terminal x) :
    ∃ Z, M.Stacked s n hd x Z := by
  have sel (T : CarrierSet U) (q : Fin M.count) : ∃ (I : Type) (_ : Finite I)
      (Q : GlobalTests s I P.r T.val x.center P.p P.n (M.scale q.val) (U.degree T.val.card)),
      Nat.card I ≤ n ∧ Q.GoodCenter ∧ Q.Interior :=
    hp x hx ht T.val T.property q.val q.isLt
  choose I FI Q size good interior using sel
  have piece (T : CarrierSet U) (q : Fin M.count) (m : Fin T.val.card) :=
    letI := FI T q
    M.one_block hx T.val T.property q.val m.val (Q T q) hd (size T q) (interior T q)
  choose Z deg applyZ using piece
  refine ⟨fun i ↦ Z i.1 i.2.1 i.2.2.1 i.2.2.2,fun i ↦ deg _ _ _ _,?_⟩
  intro y hy β _ B h E H _ _ _ _ D T hT q hq
  let A : CarrierSet U := ⟨T,hT⟩
  let l : Fin M.count := ⟨q,hq⟩
  refine ⟨I A l,FI A l,Q A l,good A l,interior A l,?_⟩
  intro m hm
  exact applyZ A l ⟨m,hm⟩ y (fun j ↦ hy ⟨A,l,⟨m,hm⟩,j⟩) h D

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Section 20, arbitrarily high auxiliary degrees

The normalized rows of the full window include an independent tuple.
A single coefficient check per tuple transfers any target, including
a non-unit and the zero polynomial. The new degree bound only affects
the numerical guard, never the degree of the propagation space.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Gauss.Window

open MvPolynomial Set Module Weighted.Advance

variable {K Γ k I U V J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {B D : ℕ} [Fintype J] [DecidableEq J] [Fintype I]
    {b : Basis J K (restrictTotalDegree I K B)} {Y : I → MvPolynomial U K}
    {Z : I → MvPolynomial V K} {s : K} (w : Window u b Y s) (r : Data u k)

include w in
omit [Fintype I] in
theorem make_unit (f : MvPolynomial I K) :
    ∃ p : MvPolynomial I K, r.test (noisy Y s) p = 1 ∧ p.totalDegree ≤ f.totalDegree ∧
      ∀ {V : Type} (Z : I → MvPolynomial V K),
      r.test (noisy Z s) p = 1 → r.test (noisy Z s) f = r.test (noisy Y s) f := by
  by_cases h : f = 0
  · refine ⟨1,map_one _,by simp,?_⟩
    intro V Z _
    rw [h,map_zero,map_zero]
  have hz := independent_noise Y w.ne
  have hn : (aeval (noisy Y s)) f ≠ 0 := (map_ne_zero_iff _ hz).mpr h
  obtain ⟨c,hc,ht⟩ := normalized u hn
  have hg : u c * r.test (noisy Y s) f = 1 := by
    rw [norm_C_mul] at ht
    exact ht
  refine ⟨C c * f,?_,?_,?_⟩
  · rw [map_mul,r.test_C,hg]
  · simpa only [totalDegree_C,zero_add] using totalDegree_mul (C c) f
  · intro V Z he
    rw [map_mul,r.test_C] at he
    exact mul_left_cancel₀ (u.pos_iff.mpr hc).ne' (he.trans hg.symm)

variable [Finite U] {d : ℕ}

theorem all_rows
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hY : ∀ j i, degreeOf j (Y i) ≤ d) :
    ∃ g : I → J, AlgebraicIndependent k
      (r.residue (noisy Y s) ∘ (w.self.tests r ∘ g)) := by
  have ht := r.row_trdeg w.ne w.win w.self.forward w.self.back hr hd hb hY
  obtain ⟨y,hy,he⟩ := choose_generators ht
  choose a ha using hy
  exact ⟨a, (show r.residue (noisy Y s) ∘ (w.self.tests r ∘ a) = y from
    funext ha).symm ▸ he⟩

include w in
theorem extra {n : ℕ} (F : Fin n → MvPolynomial I K) (hF : ∀ i, (F i).totalDegree ≤ D)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hY : ∀ j i, degreeOf j (Y i) ≤ d) :
    ∃ S : Fin (slots (Fintype.card I) n (Fintype.card J)) → MvPolynomial I K,
      (∀ i, (S i).totalDegree ≤ guardCap (Fintype.card I) (max B D)) ∧
      ∀ (W : Valuation (MvPolynomial I K) Γ),
      (∀ i, W (S i) = r.test (noisy Y s) (S i)) →
      ∀ {V : Type} (Z : I → MvPolynomial V K),
        (∀ p, W p ≤ r.test (noisy Z s) p) →
        Prefer u (restrictTotalDegree I K B) Y Z s →
        ∀ i, r.test (noisy Z s) (F i) = r.test (noisy Y s) (F i) := by
  choose H hu he hp using fun i ↦ w.make_unit r (F i)
  have hf (i : J) : (w.goal i).totalDegree ≤ max B D :=
    le_trans ((mem_restrictTotalDegree ..).mp (frame _ _ w.col s i).property) (le_max_left ..)
  have hh := frozen u (r.test (noisy Y s)) w.goal H hu hf
    (fun i ↦ ((he i).trans (hF i)).trans (le_max_right ..)) (Nat.card_eq_fintype_card.le)
  rw [Fintype.card_fin] at hh
  obtain ⟨S,hs,hw⟩ := hh
  obtain ⟨g,hi⟩ := w.all_rows r hr hd hb hY
  refine ⟨S,hs,?_⟩
  intro W h V Z le hZ i
  exact hp i Z ((hw _ h).transfer (r.comparison _) rfl (r.test_C _) le
    ((prefer_iff _ _ _ Z w.ne w.win).mp hZ) g (w.self.tests r ∘ g)
    (fun _ ↦ rfl) hi i)

end Weighted.Gauss.Window

end

/-!
# Interface for the high-degree auxiliary targets

Only the tests at the frozen chart are provided here. Preservation of
their values on the punctured chart is conditional on the ordinary
bounded-degree comparison there, and is proved by the numerical guards.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    (j size bound : ℕ → ℕ) (x : State Ω L α)

open Weighted.Advance

abbrev Target (P : Plan Ω L Γ k α ι) (T : Finset Ω) :=
  Set (MvPolynomial (Entry (n := P.n) T) L)

def Matched (T R : Finset Ω) (q : ℕ) (Z : Target P T) (y : State Ω L α) : Prop :=
  ∀ f ∈ Z,
    P.r.test (noisy (samples T R P.n y.center P.p) (M.scale q)) f =
      P.r.test (noisy (U.obs x T) (M.scale q)) f

def Requested : Prop :=
  ∀ x, P.Legal x → P.Terminal x →
    ∀ (i : ℕ) (T J : Finset Ω) (q : ℕ), J ⊆ T → T.card = j (i+1) →
      T.card ≤ U.limit → T.card - j i ≤ J.card → q < M.count →
    ∃ Z : Target P T, Z.Finite ∧ Z.ncard ≤ size T.card ∧
      (∀ f ∈ Z, f.totalDegree ≤ bound T.card) ∧
      ∀ y, P.Legal y → ∀ A R : Finset Ω, A ⊆ R → T ⊆ R → A.card ≤ j i → T \ A = J →
        U.dominates x y T (R \ J) (M.scale q) → M.Matched x T (R \ J) q Z y →
        Nonempty (Frame A T R P.n y.center P.p (M.scale q) (U.degree A.card) (Valued.ord P.u))

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Realizing auxiliary targets as scalar requests at the numerical center
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Count

open MvPolynomial Set

theorem enumerate {I K : Type} [Field K] {Z : Set (MvPolynomial I K)} {n D : ℕ}
    (h : Z.Finite) (hN : Z.ncard ≤ n) (hD : ∀ f ∈ Z, f.totalDegree ≤ D) :
    ∃ F : Fin n → MvPolynomial I K, (∀ i, (F i).totalDegree ≤ D) ∧ Z ⊆ range F := by
  classical
  letI := h.fintype
  have hh : Fintype.card Z ≤ Fintype.card (Fin n) := by
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  let F := Function.extend e (fun i : Z ↦ i.val) (fun _ ↦ 0)
  have he : ∀ i, F (e i) = i.val := e.injective.extend_apply _ _
  refine ⟨F,?_,fun f hf ↦ ⟨e ⟨f,hf⟩,he _⟩⟩
  intro j
  by_cases hz : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hz
    rw [he]
    exact hD _ i.property
  · rw [show F j = 0 from Function.extend_apply' _ _ _ hz,totalDegree_zero]
    exact Nat.zero_le _

end Weighted.Count

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot Set
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    (j size bound : ℕ → ℕ) (x : State Ω L α)

open Weighted.Advance

def targetCap (U : P.Assignment) (size : ℕ → ℕ) (T : Finset Ω) :=
  slots (Fintype.card (Entry (n := P.n) T)) (size T.card) (Fintype.card (U.Tests T))

def targetPrice (U : P.Assignment) (bound : ℕ → ℕ) (T : Finset Ω) :=
  guardCap (Fintype.card (Entry (n := P.n) T)) (max (U.degree T.card) (bound T.card))

theorem cover (hx : P.Legal x) (T : Finset Ω) (hT : T.card ≤ U.limit) (q : ℕ)
    (degree : Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) T)) P.n ≤ U.degree T.card)
    (Z : Target P T) (h : Z.Finite) (hN : Z.ncard ≤ size T.card)
    (hD : ∀ f ∈ Z, f.totalDegree ≤ bound T.card) :
    ∃ S : Fin (targetCap U size T) → P.Auxiliary,
      (∀ i, (S i).f.totalDegree ≤ targetPrice U bound T) ∧
      ∀ y, (∀ i, (S i).matchesReference x y) →
        ∀ R, U.dominates x y T R (M.scale q) → M.Matched x T R q Z y := by
  obtain ⟨F,hd,hf⟩ := Weighted.Count.enumerate h hN hD
  have hr : 1 ≤ Fintype.card (Entry (n := P.n) T) := by
    rw [entry_card]
    exact le_trans (pow_pos (Nat.succ_pos _) _) (Nat.le_add_right _ _)
  let w := M.window x hx T hT q
  obtain ⟨L',hL,hg⟩ := w.extra P.r F hd hr P.hn degree (U.degree_of_obs x T)
  choose S he ha using fun i ↦ Plan.attach (P := P) (U.idx T) T (U.covers T hT)
    (M.scale q) (U.scaleBound _) (L' i)
  refine ⟨S,fun i ↦ (he i).trans (hL i),?_⟩
  intro y hy R hdom f hm
  obtain ⟨i,rfl⟩ := hf hm
  exact hg _ (fun i ↦ ha i x y (hy i)) _
    (fun p ↦ scalar_upper P.u T R P.n P.p (M.scale q) p y.center) hdom i

end WeightedCube.Carrier.Plan.Assignment.Partition

end
