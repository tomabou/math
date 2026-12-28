import WeightedEdmonds.Cube.Precision
import WeightedEdmonds.Cube.Profiles

/-!
# The initial scale and integral input coefficients

At a unit scale all integral observed tuples give the same scalar values.
A precision lift with integral generators and constants from a trivially
valued field supplies the integrality of the ambient polynomial, even if
the lift is only congruent to it.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan

open MvPolynomial Module Weighted.Gauss Table Spectrum Slot
open scoped Classical

variable {Ω L Γ k α ι F J : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] {P : Plan Ω L Γ k α ι}
    [Field F] [Algebra F L] (D : P.ConstantData F)

namespace ConstantData

include D

theorem base_bound (c : F) : P.u (algebraMap F L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (D.trivial c hc).le

theorem center_bound {x : State Ω L α} (hx : P.Legal x) (i : Ω) :
    x.center i ∈ P.u.integer := by
  obtain ⟨a,ha⟩ := D.allowed _ hx.allowed i
  rw [← ha]
  exact D.base_bound a

theorem input_bound [Fintype J] (g : J → L) (hg : ∀ j, P.u (g j) ≤ 1)
    (q : J → MvPolynomial Ω F) (hq : norm P.u (combination g q - P.p) ≤ P.u P.s)
    (hs : P.u P.s ≤ 1) : norm P.u P.p ≤ 1 := by
  have hc : norm P.u (combination g q) ≤ 1 := by
    apply norm_sum_le
    intro j
    rw [norm_C_mul]
    have hq' : norm P.u (MvPolynomial.map (algebraMap F L) (q j)) ≤ 1 := by
      apply (norm_le_iff P.u).mpr
      intro d
      rw [coeff_map]
      exact D.base_bound _
    exact mul_le_one₀ (hg j) zero_le' hq'
  apply (norm_le_iff P.u).mpr
  intro d
  have hmem : coeff d (combination g q) ∈ P.u.integer := (norm_le_iff _).mp hc d
  have hdiff : coeff d (combination g q - P.p) ∈ P.u.integer :=
    (norm_le_iff _).mp (hq.trans hs) d
  rw [coeff_sub] at hdiff
  have he := P.u.integer.sub_mem hmem hdiff
  rw [sub_sub_cancel] at he
  exact he

theorem observation_bound (hp : norm P.u P.p ≤ 1) {x : State Ω L α} (hx : P.Legal x)
    (A R : Finset Ω) (i : Entry (n := P.n) A) :
    norm P.u (samples A R P.n x.center P.p i) ≤ 1 := by
  cases i with
  | inl j =>
    exact (norm_le_iff _).mpr (joint_in_ring A R x.center P.p P.u.integer
      (D.center_bound hx) ((norm_le_iff _).mp hp) (exponent A P.n j))
  | inr j =>
    let b : Ω → P.u.integer := fun i => ⟨x.center i,D.center_bound hx i⟩
    have h := integral (u := P.u) (point (active R) b j.val)
    rw [map_point] at h
    exact h

theorem unit_scale (hp : norm P.u P.p ≤ 1) {x y : State Ω L α}
    (hx : P.Legal x) (hy : P.Legal y) (A R S : Finset Ω) {t : L} (ht : P.u t = 1)
    (f : MvPolynomial (Entry (n := P.n) A) L) :
    norm P.u (aeval (noisy (samples A R P.n x.center P.p) t) f) =
    norm P.u (aeval (noisy (samples A S P.n y.center P.p) t) f) := by
  have hn := P.u.pos_iff.mp (show 0 < P.u t by rw [ht];exact zero_lt_one)
  apply same_precision _ _ hn
  intro i
  rw [ht]
  apply (norm_le_iff P.u).mpr
  intro e
  rw [coeff_sub]
  exact P.u.integer.sub_mem ((norm_le_iff _).mp (D.observation_bound hp hx A R i) e)
    ((norm_le_iff _).mp (D.observation_bound hp hy A S i) e)

end ConstantData
end WeightedCube.Carrier.Plan

end

/-!
# Comparing the numerical state with the frozen reference

The carrier induction uses the final center in both its observations.
Every bound in that induction can instead use the frozen reference, at
unchanged degree. This is what allows the local propagation argument to
use its preselected window basis on the frozen chart.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment

open MvPolynomial Module Weighted.Gauss Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} (U : P.Assignment)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)

def dominates (x y : State Ω L α) (A R : Finset Ω) (s : L) : Prop :=
  Prefer P.u (restrictTotalDegree (Entry (n := P.n) A) L (U.degree A.card))
    (U.obs x A) (samples A R P.n y.center P.p) s

include h in
theorem stable (A : Finset Ω) (hA : A.card ≤ U.limit) (t : L) (ht : P.u P.s ≤ P.u t)
    (f : MvPolynomial (Entry (n := P.n) A) L) :
    norm P.u (aeval (noisy (U.obs y A) t) f) =
      norm P.u (aeval (noisy (U.obs x A) t) f) := by
  have hp (i : α) (ei : (P.a i).A = A) :
      norm P.u (aeval (noisy (samples A (y.refs i) P.n y.center P.p) t) f) =
      norm P.u (aeval (noisy (samples A (x.refs i) P.n x.center P.p) t) f) := by
    subst A
    rw [h.same]
    exact h.stable i t ht f
  exact hp _ (U.covers A hA)

include h in
theorem ok (A R : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :
    (U.problem y).OK A R (q+1) ↔ U.dominates x y A R (U.scale (q+1)) := by
  rw [ok_iff P.u _ rfl _ _ _ (Nat.succ_pos q)]
  constructor
  · intro hp f hf
    rw [← U.stable h A hA _ (U.scaleBound _) f]
    exact hp f ((mem_restrictTotalDegree _ _ _).mp hf)
  · intro hp f hf
    have he := hp f ((mem_restrictTotalDegree _ _ _).mpr hf)
    rw [← U.stable h A hA _ (U.scaleBound _) f] at he
    exact he

namespace Partition

variable {U} (M : U.Partition)

include h in
theorem interior (A R : Finset Ω) (hA : A.card ≤ U.limit) {q : ℕ} (hq : q < M.count) :
    (U.problem y).OK A R (q+1) ↔ U.dominates x y A R (M.scale q) := by
  rw [M.scale_eq hq]
  exact U.ok h A R hA q

theorem bounded_degree (A : Finset Ω) (hA : A.card ≤ U.limit) :
    U.degree A.card ≤ M.H := by
  have hp : 1 ≤ (Fintype.card (Entry (n := P.n) A)+U.degree A.card).choose (U.degree A.card) :=
    Nat.choose_pos (Nat.le_add_left _ _)
  rw [entry_card] at hp
  exact (Nat.le_mul_of_pos_left _ hp).trans (M.cap _ hA)

theorem bounded_sum (A : Finset Ω) (hA : A.card ≤ U.limit) :
    (∑ j, (U.standard A j).val.totalDegree) ≤ M.H := by
  apply (test_slope L (Entry (n := P.n) A) (U.degree A.card)).trans
  rw [entry_card]
  exact M.cap _ hA

include h in
theorem to_right (A R : Finset Ω) (hA : A.card ≤ U.limit) {q : ℕ} (hq : q < M.count)
    (ho : (U.problem y).OK A R (q+1)) :
    U.dominates x y A R (M.edge (q+1)) := by
  let w := M.window x h.frozen A hA q
  have hs : Safe P.u M.E M.H (M.scale q) (M.edge (q+1)) :=
    Mesh.factorial_safe M.discrete M.pos M.small (M.middle _ (M.valid q))
      (M.step_next q hq) (by rw [M.before hq];omega) (by rw [M.before hq])
  have ht : M.edge (q+1) ≠ 0 := by
    rw [← M.right x h.frozen hA hq]
    exact w.pos
  exact prefer_moves w.win w.ne ht (test_fields M.E _)
    (samples_over A _ _ _ _ M.E M.powers (M.centers _ h.frozen.allowed))
    (samples_over A R _ _ _ M.E M.powers (M.centers _ h.last.allowed))
    (M.bounded_sum A hA) (M.bounded_degree A hA) hs
    ((M.interior h A R hA hq).mp ho)

variable {F : Type} [Field F] [Algebra F L]

include h in
theorem to_left (D : P.ConstantData F) (hp : norm P.u P.p ≤ 1)
    (A R : Finset Ω) (hA : A.card ≤ U.limit) {q : ℕ} (hq : q < M.count)
    (ho : (U.problem y).OK A R q) :
    U.dominates x y A R (M.window x h.frozen A hA q).left := by
  rw [M.left x h.frozen hA hq]
  cases q with
  | zero =>
    intro f _
    exact (D.unit_scale hp h.last h.frozen A R _ M.start f).le
  | succ q => exact M.to_right h A R hA ((Nat.lt_succ_self _).trans hq) ho

end Partition
end WeightedCube.Carrier.Plan.Assignment

end

/-!
# Turning ordered coverage into the pivot comparison for retained tests

For a nonexceptional sample, every lower nonpivot comes from a literal
smaller table. The dominant smaller charts force projection of all
retained translation vectors. With lower injectivity this gives exactly
the inclusion of pivot sets in the three-list argument.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι E H G : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] {P : Plan Ω L Γ k α ι}
    {U : P.Assignment} (M : U.Partition) (x : State Ω L α) (hx : P.Legal x)
    [Field E] [Field H] [Algebra k E] [Algebra E H] [LinearOrder G]
    (D : Independent Ω k E H P.n) (key : Name Ω → G) (hkey : Function.Injective key)
    (s : ℕ)

def Covered (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ) : Prop :=
  ∀ i ∈ M.nonpivots x hx D key hkey s T hT q,
    ∃ A : Finset Ω, ∃ hA : A ⊆ T, ∃ hM : A.card ≤ U.limit,
      A.card ≤ m ∧ ∃ a ∈ M.nonpivots x hx D key hkey s A hM q,
        inclusion A T P.n hA a = i

variable [Fintype Ω] (ht : P.Terminal x) (hc : ∀ i, (P.a i).count ≤ P.width)

def subchart (A T : Finset Ω) (hA : A ⊆ T) (hT : T.card ≤ U.limit) (q : ℕ) :=
  U.projected x hx ht hc hA hT (M.window x hx A ((Finset.card_le_card hA).trans hT) q)
    (M.inside x hx A ((Finset.card_le_card hA).trans hT) q)

def Projects (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    (V : Submodule H (Entry (n := P.n) T → H)) : Prop :=
  ∀ A : Finset Ω, ∀ hA : A ⊆ T, A.card ≤ m → ∀ v ∈ V,
    v ∘ inclusion A T P.n hA ∈ (M.subchart x hx ht hc A T hA hT q).plane P.r D.y H

variable [IsAlgClosed H]

theorem projected_pivots (A T : Finset Ω) (hA : A ⊆ T) (hT : T.card ≤ U.limit) (q : ℕ) :
    letI := rowOrder A P.n key hkey
    positions ((M.subchart x hx ht hc A T hA hT q).plane P.r D.y H) =
      M.pivots x hx D key hkey A ((Finset.card_le_card hA).trans hT) q := by
  letI := rowOrder A P.n key hkey
  exact (M.subchart x hx ht hc A T hA hT q).stable
    (M.window x hx A ((Finset.card_le_card hA).trans hT) q).self
    P.r (D.free A) (D.free A) (D.noise A)

theorem passes (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    (cov : M.Covered x hx D key hkey s T hT q m)
    (V : Submodule H (Entry (n := P.n) T → H))
    (pr : M.Projects x hx D ht hc T hT q m V)
    (lo : letI := rowOrder T P.n key hkey
          positions V ⊆ lower T P.n s) :
    letI := rowOrder T P.n key hkey
    positions V ⊆ M.pivots x hx D key hkey T hT q := by
  letI := rowOrder T P.n key hkey
  intro i hi
  by_contra hn
  obtain ⟨A,hA,hM,ha,a,h,rfl⟩ := cov i ⟨lo hi,hn⟩
  letI := rowOrder A P.n key hkey
  have hp := inherit (inclusion_strict A T P.n key hkey hA) (pr A hA ha) hi
  rw [M.projected_pivots x hx D key hkey ht hc A T hA hT q] at hp
  exact h.2 hp

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Ordering the actual rows by support size

The tie breaker is a single injection of ambient names into the natural
numbers. Every lower row precedes every upper row and restricting to a
subtable preserves the relative order. No effective computation of pivots
or of this tie breaker is used in the numerical search.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Slot

open Weighted.Pivot

variable {Ω : Type} [Fintype Ω]

theorem code_exists (Ω : Type) [Fintype Ω] : ∃ f : Name Ω → ℕ, Function.Injective f := by
  have hi : Function.Injective (fun g : Ω →₀ ℕ => fun i => g i) := by
    intro f g he
    exact Finsupp.ext (congrFun he)
  haveI : Countable (Name Ω) := (hi.sumMap (Function.injective_id (α := Ω))).countable
  exact Countable.exists_injective_nat _

def priority (z : Name Ω) : ℕ ×ₗ ℕ := toLex ((supp z).card,(code_exists Ω).choose z)

theorem priority_injective : Function.Injective (priority (Ω := Ω)) := by
  intro x y h
  exact (code_exists Ω).choose_spec (congrArg Prod.snd (toLex.injective h))

variable (A : Finset Ω) (n s : ℕ)

def order := rowOrder A n priority priority_injective

theorem low_first :
    ∀ i ∈ lower A n s, ∀ j ∉ lower A n s, @LT.lt _ (order A n).toLT i j := by
  intro i hi j hj
  change priority (ambientRow A n i) < priority (ambientRow A n j)
  exact Prod.Lex.left _ _ (lt_of_le_of_lt hi (lt_of_not_ge hj))

theorem positions_low {H : Type} [Field H] (V : Submodule H (Entry (n := n) A → H))
    (h : ∀ v ∈ V, (∀ i ∈ lower A n s, v i = 0) → v = 0) :
    letI := order A n
    positions V ⊆ lower A n s := by
  letI := order A n
  exact Weighted.Pivot.low (low_first A n s) h

end WeightedCube.Carrier.Slot

end

/-!
# The two remaining local inputs on explicit samples

A propagating comparison uses only dominance at the left endpoint,
dominance at the current sample of every small subset, and coverage of
the lower nonpivots. The representative certificate is requested only
at the punctured carrier with the same dominance convention. Both use
the actual frozen chart.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n) (s : ℕ)

def Separates (T : Finset Ω) (V : Submodule H (Entry (n := P.n) T → H)) : Prop :=
  ∀ v ∈ V, (∀ i ∈ lower T P.n s, v i = 0) → v = 0

def Detects : Prop := ∀ T hT q, q < M.count →
  Separates (P := P) s T (M.plane x h.frozen D T hT q)

theorem low_of_detects (hs : M.Detects h D s) :
    M.Low x h.frozen D priority priority_injective s :=
  fun T hT q hq => positions_low T P.n s _ (hs T hT q hq)

def Propagates : Prop :=
  ∀ (T : Finset Ω) (hT : T.card ≤ U.limit) (q : ℕ), q < M.count →
    ∀ m < T.card, ∀ R : Finset Ω,
      M.Covered x h.frozen D priority priority_injective s T hT q m →
      U.dominates x y T R (M.window x h.frozen T hT q).left →
      (∀ A ⊆ T, A.card ≤ m → U.dominates x y A R (M.scale q)) →
      U.dominates x y T R (M.scale q)

def Certificates (x y : State Ω L α) (j : ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (A T R : Finset Ω) (q : ℕ),
    A ⊆ R → T ⊆ R → A.card ≤ j i → T.card = j (i+1) → T.card ≤ U.limit → q < M.count →
    U.dominates x y T (R \ (T \ A)) (M.scale q) →
    Nonempty (Frame A T R P.n y.center P.p (M.scale q) (U.degree A.card) (Valued.ord P.u))

variable {j : ℕ → ℕ} (hj : Monotone j)

variable [IsAlgClosed H] [Algebra k H] [IsScalarTower k E H]
    (degrees : ∀ A : Finset Ω, A.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)
    (hd : Monotone U.degree) (hs : M.Detects h D s)

def actualProfile (hd : Monotone U.degree)
    (degrees : ∀ A : Finset Ω, A.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)
    (hs : M.Detects h D s) :=
  M.profile x h.frozen D priority priority_injective s degrees (M.low_of_detects h D s hs)
    h.first B.small hd

variable {F : Type} [Field F] [Algebra F L] (base : P.ConstantData F)
    (hp : norm P.u P.p ≤ 1) (adv : M.Propagates h D s)
    (cert : M.Certificates x y j)
    (deep : j (Weighted.Falling.Rows.model (P.n+1) s j U.testBound hj).depth ≤ U.limit)
    (grow : ∀ i, j i + j i < j (i+1))

include base hp adv cert deep grow in
theorem checks :
    (U.problem y).Checks
      (Weighted.Falling.Rows.sample hj (M.actualProfile h D s hd degrees hs).data) := by
  constructor
  · intro i hi T R q ht hq hn ho hsub
    change T.card = j (i+1) at ht
    change q+1 ≤ M.count at hq
    have hT : T.card ≤ U.limit := ht.le.trans ((hj hi).trans deep)
    have hm : j i < T.card := by rw [ht];have := grow i;omega
    apply (M.interior h T R hT hq).mpr
    refine adv T hT q hq (j i) hm R
      ((M.actualProfile h D s hd degrees hs).ordinary hj T hT hq hn)
      (M.to_left h base hp T R hT hq ho) ?_
    intro A hA ha
    exact (M.interior h A R ((Finset.card_le_card hA).trans hT) hq).mp (hsub A hA ha)
  · intro i hi A T R q ha ht hA hT hn hq ho
    change T.card = j (i+1) at hT
    change q ≤ M.count at hq
    have hM : T.card ≤ U.limit := hT.le.trans ((hj hi).trans deep)
    cases q with
    | zero => contradiction
    | succ q =>
      have hc := cert i A T R q ha ht hA hT hM hq
        ((M.interior h T _ hM hq).mp ho)
      rw [M.scale_eq hq] at hc
      exact hc

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Independent points for all reference windows

Two extensions suffice for every finite label set. In the first
extension we adjoin independent variables for the displacements and
ambient row names. In the second, algebraically closed extension we
adjoin another independent family for those names. The literal row map
restricts the chosen variables to each observation table.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Independent

open MvPolynomial Slot
open scoped Classical

variable (k I : Type) [Field k]

theorem rational :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (y : I → E),
      AlgebraicIndependent k y := by
  let R := MvPolynomial I k
  let E := FractionRing R
  let f := IsScalarTower.toAlgHom k R E
  have hi : Function.Injective f := IsFractionRing.injective R E
  exact ⟨E,by infer_instance,by infer_instance,_,(algebraicIndependent_X I k).map' hi⟩

theorem closed :
    ∃ (H : Type) (_ : Field H) (_ : Algebra k H) (_ : IsAlgClosed H) (y : I → H),
      AlgebraicIndependent k y := by
  obtain ⟨E,_,_,y,hy⟩ := rational k I
  let H := AlgebraicClosure E
  let f := IsScalarTower.toAlgHom k E H
  exact ⟨H,by infer_instance,by infer_instance,by infer_instance,_,hy.map' f.injective⟩

variable (Ω : Type) [LinearOrder Ω] (n : ℕ)

def of_families {E H : Type} [Field E] [Field H] [Algebra k E] [Algebra E H]
    {y : Ω ⊕ Name Ω → E} {z : Name Ω → H}
    (hy : AlgebraicIndependent k y) (hz : AlgebraicIndependent E z) :
    Independent Ω k E H n := by
  refine ⟨y ∘ Sum.inl,fun T => y ∘ Sum.inr ∘ ambientRow T n,
      fun T => z ∘ ambientRow T n,?_,fun T => hz.comp _ (ambientRow_injective T n)⟩
  intro T
  have he : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ ambientRow T n) =
      y ∘ Sum.map id (ambientRow T n) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact hy.comp _ (Function.injective_id.sumMap (ambientRow_injective T n))

theorem exists_points :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E)
      (H : Type) (_ : Field H) (_ : Algebra E H) (_ : IsAlgClosed H),
      Nonempty (Independent Ω k E H n) := by
  obtain ⟨E,fE,aE,y,hy⟩ := rational k (Ω ⊕ Name Ω)
  obtain ⟨H,fH,aH,cH,z,hz⟩ := closed E (Name Ω)
  exact ⟨E,fE,aE,H,fH,aH,cH,⟨of_families k Ω n hy hz⟩⟩

end WeightedCube.Carrier.Plan.Assignment.Independent

end

/-!
# Second-list rows as actual projected tests

The same scalar test is integral on the big reference and on the new
carrier. Its reduced polynomial on the reference is the literal rename
of the reduced row on the projected chart. Inclusion of all these rows
in the algebra of a retained family forces its translation vectors to
project into the corresponding smaller translation spaces.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Hasse Weighted.Pivot Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n) (T : Finset Ω) (hT : T.card ≤ U.limit)
    (q : ℕ) (A : Finset Ω) (hA : A ⊆ T)

def liftedRow (i : U.Tests A) :
    (P.r.test (noisy (U.obs x T) (M.scale q))).integer :=
  P.r.projectTest (U.obs x T) (M.scale q) (inclusion A T P.n hA)
    ((M.subchart x h.frozen h.first B.small A T hA hT q).tests P.r i)

def subrow (i : U.Tests A) : MvPolynomial (Entry (n := P.n) T) E :=
  rename (inclusion A T P.n hA)
    ((M.subchart x h.frozen h.first B.small A T hA hT q).polys P.r D.y i)

theorem lifted_degree (hd : Monotone U.degree) (i : U.Tests A) :
    (M.liftedRow h T hT q A hA i).val.totalDegree ≤ U.degree T.card :=
  (totalDegree_rename_le (inclusion A T P.n hA) _).trans
    (((M.subchart x h.frozen h.first B.small A T hA hT q).test_deg P.r i).trans
      (hd (Finset.card_le_card hA)))

theorem lifted_read (i : U.Tests A) :
    slice (algebraMap k E) D.y (P.r.residue (noisy (U.obs x T) (M.scale q))
      (M.liftedRow h T hT q A hA i)) = M.subrow h D T hT q A hA i :=
  P.r.project_poly _ _ _ _ _ _

theorem lifted_bound (R : Finset Ω) (hp : U.dominates x y A R (M.scale q))
    (i : U.Tests A) :
    norm P.u (aeval (noisy (samples T R P.n y.center P.p) (M.scale q))
      (M.liftedRow h T hT q A hA i).val) ≤ 1 := by
  let f := (M.subchart x h.frozen h.first B.small A T hA hT q).tests P.r i
  change norm P.u (aeval _ (rename (inclusion A T P.n hA) f.val)) ≤ 1
  rw [projected_norm]
  let w := M.window x h.frozen A ((Finset.card_le_card hA).trans hT) q
  exact (prefer_iff (U.standard A) (U.obs x A) w.col
    (samples A R P.n y.center P.p) w.ne w.win).mp hp i

def second (m : ℕ) : Set (MvPolynomial (Entry (n := P.n) T) E) :=
  {f | ∃ A : Finset Ω, ∃ ha : A ⊆ T, A.card ≤ m ∧
    ∃ i, f = M.subrow h D T hT q A ha i}

theorem projects_from_second (m : ℕ)
    (S : Set (MvPolynomial (Entry (n := P.n) T) E)) (hc : Closed S) (hg : Graded S)
    (hi : M.second h D T hT q m ⊆ Algebra.adjoin E S) :
    M.Projects x h.frozen D h.first B.small T hT q m (space H hc hg) := by
  intro A ha hm v hv
  let c := M.subchart x h.frozen h.first B.small A T ha hT q
  change Same (Set.range (c.polys P.r D.y)) (v ∘ inclusion A T P.n ha) 0
  rintro _ ⟨i,rfl⟩
  change Same S v 0 at hv
  have he := (AlgHom.eqOn_adjoin_iff.mpr hv) (hi
    (show M.subrow h D T hT q A ha i ∈ M.second h D T hT q m from ⟨A,ha,hm,i,rfl⟩))
  rw [subrow,aeval_rename,aeval_rename,Pi.zero_comp] at he
  exact he

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Sparse search with the actual lower-row profile

The row sets, their finite ordered-injection coordinates, the two
variation bounds, coverage at an ordinary sample, and passage from
one sample to the next left endpoint are all supplied internally.
The hypotheses that refer to the local proof are lower injectivity,
the three-group propagation statement at an interior sample, and the
finite certificate on the punctured carrier.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Slot Spectrum
open scoped Classical

variable {Ω L Γ k α ι β F : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    [Field F] [Algebra F L] {P : Plan Ω L Γ k α ι} {U : P.Assignment}
    (M : U.Partition) (B : P.ListOfTests β) (data : P.ConstantData F)

include M in
omit [Fintype Ω] in
theorem fine_lt : P.u P.s < 1 := by
  rw [← M.final,← M.start,M.step M.count le_rfl,M.step 0 (Nat.zero_le _),
    zpow_lt_zpow_iff_right_of_lt_one₀ M.pos M.small]
  have hp := M.nonempty
  omega

include M data in
omit [Fintype Ω] in
theorem input_integral (t : L) (N : ℕ) (hs : t^N = P.s)
    (q : Fin (N+1) → MvPolynomial Ω F)
    (hq : norm P.u (combination (Spectrum.powers t N) q - P.p) ≤ P.u P.s) :
    norm P.u P.p ≤ 1 := by
  have ht : P.u t ≤ 1 := by
    by_contra! h
    have he : 1 ≤ P.u t ^ N := one_le_pow₀ h.le
    rw [← P.u.map_pow,hs] at he
    exact M.fine_lt.not_ge he
  exact data.input_bound (Spectrum.powers t N)
    (fun j => by rw [Spectrum.powers,P.u.map_pow];exact pow_le_one₀ zero_le' ht) q hq M.fine_lt.le

variable {j : ℕ → ℕ} (hj : Monotone j) (s : ℕ)
    {E H : Type} [Field E] [Field H] [Algebra k E] [Algebra E H] [IsAlgClosed H]
    [Algebra k H] [IsScalarTower k E H] (D : Independent Ω k E H P.n)

include data in
theorem prepare (hp : norm P.u P.p ≤ 1)
    (deep : j (Weighted.Falling.Rows.model (P.n+1) s j U.testBound hj).depth ≤ U.limit)
    (grow : ∀ i, j i + j i < j (i+1))
    (hd : Monotone U.degree)
    (degrees : ∀ A : Finset Ω, A.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)
    (a y : State Ω L α) (h : ComparisonPoints B a y)
    (low : M.Detects h D s) (adv : M.Propagates h D s) (cert : M.Certificates a y j) :
    ∃ W : Weighted.Falling.Rows.Data (P.n+1) s Ω U.testBound, W.P = M.count ∧
      (U.problem y).Checks (Weighted.Falling.Rows.sample hj W) := by
  exact ⟨(M.actualProfile h D s hd degrees low).data,rfl,
    M.checks h D s hj degrees hd low data hp adv cert deep grow⟩

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# The uniform local hypotheses require no supplied extension fields

This form of the theorem quantifies only over the three algebraic claims
at the final pair of charts. The independent points are obtained in two
extensions built from rational function fields and an algebraic closure.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Slot Spectrum
open scoped Classical

variable {Ω L Γ k α ι β F : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    [Field F] [Algebra F L] {P : Plan Ω L Γ k α ι} {U : P.Assignment}
    (M : U.Partition) (B : P.ListOfTests β) (data : P.ConstantData F)
    {j : ℕ → ℕ} (hj : Monotone j) (s : ℕ)

def Uniform (j : ℕ → ℕ) : Prop :=
  ∀ (E H : Type) [Field E] [Field H] [Algebra k E] [Algebra E H]
    [IsAlgClosed H] [Algebra k H] [IsScalarTower k E H],
    ∀ D : Independent Ω k E H P.n, ∀ a y, ∀ h : ComparisonPoints B a y,
      M.Detects h D s ∧ M.Propagates h D s ∧ M.Certificates a y j

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# From polynomial probes to the local carrier frame

The comparison chart needed by the punctured carrier is the concrete
Gauss chart on its coefficient rows. A matched test on a full tuple,
obtained by ignoring the raw positions, is precisely a matched test on
that coefficient chart.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω K Γ k : Type} [DecidableEq Ω] [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (A T J R W : Finset Ω) (n : ℕ)
    (b c : Ω → K) (p pStar : MvPolynomial Ω K) (t : K) {D M B : ℕ}

def EvidenceAt :=
  Positions.Evidence (Positions.box T n) (select T J J)
    (Vars.observed r (pureRows T (R \ J) n c p) t).chart
    (Vars.data r (Ω ⊕ Rows T n)).red (Valued.ord (Vars.extVal r (Ω ⊕ Rows T n)))

theorem pure_frame (hD : n*A.card ≤ D) (hj : T \ A = J)
    (hc : Nonempty (EvidenceAt r T J R n c p t D M B)) :
    Nonempty (Frame A T R n c p t B (Valued.ord u)) := by
  subst J
  obtain ⟨proof⟩ := hc
  exact ⟨{
    L₂ := Vars.RF (Ω ⊕ Rows T n) K
    F₂ := Vars.RF (Ω ⊕ Rows T n) k
    O₂ := (Vars.extVal r _).integer
    ν₂ := Valued.ord (Vars.extVal r _)
    π₂ := (Vars.data r _).red
    Q := Vars.readOuter r Ω (Rows T n)
    V := Vars.readInner r Ω (Rows T n)
    hqv := Vars.agree r _ _
    hord := Vars.joint_orders r _ _
    hbase := Vars.base_order r _ _
    D := D
    M := M
    hD := hD
    certificate := proof }⟩

theorem matches_pure (hD : n*A.card ≤ D) (hj : T \ A = J)
    {S : Set (MvPolynomial (Rows T n) K)}
    (hg : Probe.Gives r (Positions.box T n) (select T J J)
      (pureRows T W n b pStar) t D M B S)
    (ht : ∀ f : MvPolynomial (Rows T n) K,
      norm u (aeval (noisy (pureRows T W n b pStar) t) f) =
      norm u (aeval (noisy (samples T W n b p) t) (rename Sum.inl f)))
    (hm : ∀ f ∈ (rename Sum.inl '' S : Set (MvPolynomial (Rows T n ⊕ T) K)),
      norm u (aeval (noisy (samples T (R \ J) n c p) t) f) =
      norm u (aeval (noisy (samples T W n b p) t) f)) :
    Nonempty (Frame A T R n c p t B (Valued.ord u)) := by
  apply pure_frame r A T J R n c p t hD hj (M := M)
  apply hg
  intro f hf
  exact (pureRows_test u T _ n c p f).symm.trans
    ((hm _ ⟨f,hf,rfl⟩).trans (ht f).symm)

end WeightedCube.Carrier

end

/-!
# The requested list for one jet order and one degree

The degree of the largest polynomial probe depends on the table size,
the two orders and the individual degree. The comparison variables and
the carrier used after choosing these tests are arbitrary.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω K Γ k : Type} [DecidableEq Ω] [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (T J W : Finset Ω) (n : ℕ)
    (b : Ω → K) (p pStar : MvPolynomial Ω K) {s t : K} {D B R d : ℕ}

def dimension (n l : ℕ) := (n+1)^l

def maxOrder (n l D : ℕ) := max D (dimension n l ^ (D+1))

def sizeOne (n l D B : ℕ) :=
  Probe.costSize (dimension n l) l D (maxOrder n l D) B (n*l+1)

def degreeOne (n l D B : ℕ) :=
  Probe.costDegree (dimension n l) D (maxOrder n l D) B

theorem dimension_eq : Fintype.card (Rows T n) = dimension n T.card := by
  rw [Positions.box_size,Fintype.card_coe]
  rfl

def Extends (u : Valuation K Γ) (T W : Finset Ω) (n : ℕ)
    (b : Ω → K) (p : MvPolynomial Ω K) (t : K) : Prop :=
  ∀ f : MvPolynomial (Rows T n ⊕ T) K,
    norm u (aeval (noisy (samples T W n b p) t) f) =
      norm u (aeval (noisy (samples T (W ∪ T) n b p) t) f)

def Grants (u : Valuation K Γ) (T J W : Finset Ω) (n : ℕ)
    (b : Ω → K) (p : MvPolynomial Ω K) (t : K) (D B : ℕ)
    (S : Set (MvPolynomial (Rows T n ⊕ T) K)) : Prop :=
  ∀ (c : Ω → K) (A V : Finset Ω), n*A.card ≤ D → T \ A = J →
    (∀ f ∈ S, norm u (aeval (noisy (samples T (V \ J) n c p) t) f) =
      norm u (aeval (noisy (samples T W n b p) t) f)) →
    Nonempty (Frame A T V n c p t B (Valued.ord u))

include r in
theorem one_list (hJ : J ⊆ T)
    (hs : s ≠ 0) (ht : u s ≤ u t) (ht₁ : u t ≤ 1)
    (hb : ∀ i, b i ∈ u.integer) (hp : Bounded n pStar) (hu : norm u pStar ≤ 1)
    (hc : norm u (pStar - p) ≤ u s) (hx : Extends u T W n b p t)
    (hmodel : Vars.Presentation (pureRows T W n b pStar) d R)
    (hsize : (2+(R+D).choose D)^B < 2 ^ J.card) :
    ∃ S : Set (MvPolynomial (Rows T n ⊕ T) K), S.Finite ∧
      S.ncard ≤ sizeOne n T.card D B ∧
      (∀ f ∈ S, f.totalDegree ≤ degreeOne n T.card D B) ∧
      Grants u T J W n b p t D B S := by
  have he (f : MvPolynomial (Rows T n) K) :
      norm u (aeval (noisy (pureRows T (W ∪ T) n b pStar) t) f) =
      norm u (aeval (noisy (pureRows T W n b pStar) t) f) := by
    rw [true_test u T _ n b p _ hb hs hc ht,true_test u T W n b p _ hb hs hc ht,hx]
  have hi : 1 ≤ Fintype.card (Rows T n) := by
    rw [dimension_eq]
    exact pow_pos (Nat.succ_pos _) _
  have hM : Fintype.card (Rows T n) ^ D ≤ maxOrder n T.card D := by
    rw [dimension_eq] at hi ⊢
    exact (Nat.pow_le_pow_right hi (Nat.le_succ _)).trans (le_max_right ..)
  have hd (i : Rows T n) : Passage.size ((Positions.box T n).e i) ≤ n*T.card+1 := by
    have h := Positions.box_order (α := T) n i
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.le_succ _)
  have h₁ := observed_integral r _ (pureRows_integral u T W n b pStar hb hu) ht₁
  have h₂ := orbit_bound r T W (select T J J) n b pStar hp he
  rw [← Fintype.card_coe] at hsize
  obtain ⟨S,hfin,hbound,hdegree,hg⟩ := Probe.choose_targets r (Positions.box T n)
    (select T J J) _ (Nat.succ_pos _) hd hi hM (le_max_left ..)
    (u.pos_iff.mp ((u.pos_iff.mpr hs).trans_le ht)) h₁ hmodel h₂ hsize
    (show Fintype.card J ≤ T.card from by rw [Fintype.card_coe]; exact Finset.card_le_card hJ)
  rw [dimension_eq] at hbound hdegree
  refine ⟨rename Sum.inl '' S,hfin.image _,(Set.ncard_image_le hfin).trans hbound,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (totalDegree_rename_le _ a).trans (hdegree a ha)
  · intro c A V hA hJ' h
    exact matches_pure r A T J V W n b c p pStar t hA hJ' hg
      (true_test u T W n b p pStar hb hs hc ht) h

end WeightedCube.Carrier

end
