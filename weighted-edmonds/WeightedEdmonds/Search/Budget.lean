import WeightedEdmonds.Search.Pool

/-!
# Combining all puncture patterns

The same row of the list applies for all smaller sets A producing
a particular puncture of T, and for every ambient carrier R. In
particular R is never enumerated.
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

abbrev Ledger (p : ℕ) (U : P.Assignment) (size : ℕ → ℕ) :=
  (T : CarrierSet U) × Fin p × ↥(T.val.powerset) × Fin (targetCap U size T.val)

def ledgerPrice {p : ℕ} {size : ℕ → ℕ} {U : P.Assignment} (bound : ℕ → ℕ)
    (i : Ledger p U size) := targetPrice U bound i.1.val

variable (need : M.Requested j size bound) (grow : ∀ i, j i + j i < j (i+1))
    (hx : P.Legal x) (ht : P.Terminal x)
    (degrees : ∀ A : Finset Ω, A.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)

include need grow hx ht in
omit [Fintype Ω] in
theorem puncture (T J : Finset Ω) (hT : T.card ≤ U.limit) (hJ : J ⊆ T) (q : ℕ) (hq : q < M.count) :
    ∃ Z : Target P T, Z.Finite ∧ Z.ncard ≤ size T.card ∧
      (∀ f ∈ Z, f.totalDegree ≤ bound T.card) ∧
      ∀ i, T.card = j (i+1) → ∀ y, P.Legal y →
      ∀ A R : Finset Ω, A ⊆ R → T ⊆ R → A.card ≤ j i → T \ A = J →
        U.dominates x y T (R \ J) (M.scale q) → M.Matched x T (R \ J) q Z y →
        Nonempty (Frame A T R P.n y.center P.p (M.scale q) (U.degree A.card) (Valued.ord P.u)) := by
  by_cases h : ∃ i, T.card = j (i+1) ∧ T.card - j i ≤ J.card
  · obtain ⟨i,hi,hl⟩ := h
    obtain ⟨Z,hZ,hN,hD,he⟩ := need x hx ht i T J q hJ hi hT hl hq
    have hm : StrictMono j := strictMono_nat_of_lt_succ (fun i ↦ (Nat.le_add_right _ _).trans_lt (grow i))
    refine ⟨Z,hZ,hN,hD,?_⟩
    intro i' hi'
    have hij := hm.injective (hi.symm.trans hi')
    have h' : i' = i := by omega
    subst i'
    exact he
  · refine ⟨∅,finite_empty,by simp,by simp,?_⟩
    intro i hi y hy A R ha hr hA hJ'
    subst J
    exact (h ⟨i,hi,(Nat.sub_le_sub_left hA _).trans (Finset.le_card_sdiff _ _)⟩).elim

include need grow hx ht degrees in
theorem ledger :
    ∃ Z : Ledger M.count U size → P.Auxiliary,
      (∀ i, (Z i).f.totalDegree ≤ ledgerPrice bound i) ∧
      ∀ y, P.Legal y → (∀ i, (Z i).matchesReference x y) → M.Certificates x y j := by
  have piece (T : CarrierSet U) (q : Fin M.count) (J : ↥T.val.powerset) :=
    M.puncture j size bound x need grow hx ht T.val J.val T.property
      (Finset.mem_powerset.mp J.property) q q.isLt
  choose Z finite card deg existsFrame using piece
  have ask (T : CarrierSet U) (q : Fin M.count) (J : ↥T.val.powerset) :=
    M.cover size bound x hx T.val T.property q (degrees T.val T.property)
      (Z T q J) (finite T q J) (card T q J) (deg T q J)
  choose F small reach using ask
  refine ⟨fun i ↦ F i.1 i.2.1 i.2.2.1 i.2.2.2,fun i ↦ small _ _ _ _,?_⟩
  intro y hy h i A T R q ha ht' hA hi hT hq dom
  let B : CarrierSet U := ⟨T,hT⟩
  let J : ↥B.val.powerset := ⟨T \ A,Finset.mem_powerset.mpr Finset.sdiff_subset⟩
  let l : Fin M.count := ⟨q,hq⟩
  exact existsFrame B l J i hi y hy A R ha ht' hA rfl dom
    (reach B l J y (fun a ↦ h ⟨B,l,J,a⟩) _ dom)

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# A single finite list of numerical guards

The required grid width only depends on the numerical parameters,
the charges of the observers and the fixed common conditions.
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
    (s n : ℕ) (j size bound : ℕ → ℕ)

open Weighted.Advance

abbrev Receipt (p : ℕ) (U : P.Assignment) (s n : ℕ) (size : ℕ → ℕ) :=
  Stack p U s n ⊕ Ledger p U size

def tariff {p : ℕ} {U : P.Assignment} {s n : ℕ} {size : ℕ → ℕ} (bound : ℕ → ℕ)
    (i : Receipt p U s n size) : ℕ :=
  Sum.elim stackPrice (ledgerPrice bound) i

def charge (p : ℕ) (U : P.Assignment) (s n : ℕ) (size bound : ℕ → ℕ) :=
  ∑ i : Receipt p U s n size, P.n * tariff bound i

def Affordable : Prop :=
  cost P.a + (fees P.common + charge M.count U s n size bound) < P.grid.card

variable (prep : M.Prepared s n) (need : M.Requested j size bound)
    (grow : ∀ i, j i + j i < j (i+1)) (hd : Monotone U.degree)
    (degrees : ∀ A : Finset Ω, A.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)

include prep need grow hd degrees in
theorem arrange (x : State Ω L α) :
    ∃ Z : Receipt M.count U s n size → P.Auxiliary,
      ∀ _ : P.Legal x, ∀ _ : P.Terminal x,
      (∀ i, (Z i).f.totalDegree ≤ tariff bound i) ∧
      ∀ y, (∀ i, (Z i).matchesReference x y) →
      ∀ {β : Type} [Fintype β] {B : P.ListOfTests β} (h : ComparisonPoints B x y)
        {E H : Type} [Field E] [Field H] [Algebra k E] [Algebra E H]
        (D : Independent Ω k E H P.n), M.Watched h D s hd ∧ M.Certificates x y j := by
  by_cases h : P.Legal x ∧ P.Terminal x
  · obtain ⟨W,hw,hg⟩ := M.stack s n hd x prep h.1 h.2
    obtain ⟨V,hv,hf⟩ := M.ledger j size bound x need grow h.1 h.2 degrees
    refine ⟨Sum.elim W V,fun _ _ ↦ ⟨?_,?_⟩⟩
    · intro i
      cases i with
      | inl i => exact hw i
      | inr i => exact hv i
    · intro y hy β _ B hp E H _ _ _ _ D
      exact ⟨hg y (fun i ↦ hy (.inl i)) hp D,hf y hp.last (fun i ↦ hy (.inr i))⟩
  · exact ⟨fun _ ↦ ⟨U.idx ∅,P.s,le_rfl,0⟩,fun hx ht ↦ (h ⟨hx,ht⟩).elim⟩

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Field-independent numerical bounds for the auxiliary list

The final expression is linear in the number p of intervals and has
a single factor (m+1)^L depending on the number m of ambient labels.
All other factors are explicit natural numbers computed on L or fewer
labels. No monotonicity of the external degree or count is required.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Budget

open Weighted.Advance Weighted.Gauss

def upper (L : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range (L+1), f i

theorem inside {i L : ℕ} (hi : i ≤ L) (f : ℕ → ℕ) : f i ≤ upper L f :=
  Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem total {I : Type} [Fintype I] {a : ℕ} (f : I → ℕ) (h : ∀ i, f i ≤ a) :
    (∑ i, f i) ≤ Fintype.card I * a := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

def entries (d t : ℕ) := (d+1)^t+t
def rows (d : ℕ) (B : ℕ → ℕ) (t : ℕ) := (entries d t + B t).choose (B t)
def lifts (s d b n t : ℕ) := t^s * (2^t * (n * (d*b+1)^t)) + 1

def generators (s d n : ℕ) (B : ℕ → ℕ) (t : ℕ) :=
  rows d B t + 2^t * upper t (rows d B) + lifts s d (B t) n t

def propagation (s d n : ℕ) (B : ℕ → ℕ) (t : ℕ) :=
  slots (entries d t) (rows d B t) (Derived.cap (entries d t) (B t) (generators s d n B t))

def punctures (d : ℕ) (B size : ℕ → ℕ) (t : ℕ) := slots (entries d t) (size t) (rows d B t)

def blockCount (s d n : ℕ) (B size : ℕ → ℕ) (t : ℕ) :=
  t * propagation s d n B t + 2^t * punctures d B size t

def blockDegree (d : ℕ) (B bound : ℕ → ℕ) (t : ℕ) :=
  guardCap (entries d t) (B t) + guardCap (entries d t) (max (B t) (bound t))

def count (m p L s d n : ℕ) (B size : ℕ → ℕ) :=
  (m+1)^L * p * upper L (blockCount s d n B size)

def bill (m p L s d n : ℕ) (B size bound : ℕ → ℕ) :=
  count m p L s d n B size * (d * upper L (blockDegree d B bound))

theorem slots_mono (r k : ℕ) {x y : ℕ} (h : x ≤ y) : slots r k x ≤ slots r k y :=
  Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

variable {Ω : Type} {L : ℕ}

def put (A : {A : Finset Ω // A.card ≤ L}) (i : Fin L) : Option Ω :=
  if h : i.val < A.val.card then some (A.val.equivFin.symm ⟨i.val,h⟩).val else none

theorem put_mem (A : {A : Finset Ω // A.card ≤ L}) (i : Ω) :
    i ∈ A.val ↔ ∃ j, put A j = some i := by
  constructor
  · intro h
    let a : A.val := ⟨i,h⟩
    let t := A.val.equivFin a
    refine ⟨⟨t.val,lt_of_lt_of_le t.isLt A.property⟩,?_⟩
    rw [put,dif_pos (show t.val < A.val.card from t.isLt)]
    simp [t,a]
  · rintro ⟨j,h⟩
    rw [put] at h
    split at h
    · rw [← Option.some.inj h]
      exact Subtype.property _
    · contradiction

theorem sets [Fintype Ω] [DecidableEq Ω] :
    Fintype.card {A : Finset Ω // A.card ≤ L} ≤ (Fintype.card Ω+1)^L := by
  have hinj : Function.Injective (put (Ω := Ω) (L := L)) := by
    intro A B h
    apply Subtype.ext
    ext i
    rw [put_mem,put_mem,h]
  have he := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at he

end Weighted.Budget

end

/-!
# A uniform estimate at each cardinality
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
    (T : Finset Ω) (m s n : ℕ)

open Weighted.Advance Weighted.Budget WSlope.High

omit [Fintype Ω] in
theorem rows_eq :
    Fintype.card (U.Tests T) = rows P.n U.degree T.card := by
  rw [← Module.finrank_eq_card_basis (U.standard T),Weighted.Count.finrank_total,entry_card]
  rfl

theorem pieces_le : Fintype.card (partIndex T m) ≤ 2^T.card := by
  let f (A : partIndex T m) : ↥T.powerset :=
    ⟨A.val,Finset.mem_powerset.mpr A.property.1⟩
  have hi : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun Y : ↥T.powerset ↦ Y.val) h)
  simpa only [Fintype.card_coe,Finset.card_powerset] using Fintype.card_le_of_injective _ hi

theorem smaller_le :
    Fintype.card ((A : partIndex T m) × U.Tests A.val) ≤
      2^T.card * upper T.card (rows P.n U.degree) := by
  rw [Fintype.card_sigma]
  refine (total _ ?_).trans (Nat.mul_le_mul_right _ (pieces_le T m))
  intro A
  rw [rows_eq]
  exact Weighted.Budget.inside (Finset.card_le_card A.property.1) _

omit [Fintype Ω] in
theorem displacement_le (d b : ℕ) :
    rawCap T s d b n ≤ lifts s d b n T.card := by
  let f : WSlope.Global.Block s T → (Fin s → T) := fun e ↦ e
  have hi : Function.Injective f := fun _ _ h ↦ Function.Embedding.ext (congrFun h)
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  rw [rawCap,Fintype.card_finset,Fintype.card_coe]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl

theorem pooled_le :
    poolCap U T m s n ≤ generators s P.n n U.degree T.card := by
  rw [poolCap,rows_eq]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (smaller_le T m)) (displacement_le T s n _ _)

theorem guarded_le : passesCap U T m s n ≤ propagation s P.n n U.degree T.card := by
  rw [passesCap,localCap,entry_card,rows_eq]
  exact slots_mono _ _ (Nat.mul_le_mul_right _ (Nat.add_le_add (pooled_le T m s n) le_rfl))

omit [Fintype Ω] in
theorem targets_eq (size : ℕ → ℕ) :
    targetCap U size T = punctures P.n U.degree size T.card := by
  rw [targetCap,entry_card,rows_eq]
  rfl

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Total number and price of the auxiliary tests

Both bounds are independent of the coefficient field and of the
observed values. This also avoids a dependence of the required
grid on a sequence of states generated from that same grid.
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
    (T : Finset Ω) (m s n : ℕ)

open Weighted.Advance Weighted.Budget WSlope.High

variable (p : ℕ) (size bound : ℕ → ℕ)

theorem propagations :
    Fintype.card ((a : Fin T.card) × Fin (passesCap U T a.val s n)) ≤
      T.card * propagation s P.n n U.degree T.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := total (fun a : Fin T.card ↦ passesCap U T a.val s n)
    (fun a ↦ guarded_le T a.val s n)
  rwa [Fintype.card_fin] at h

theorem receipt_le (U : P.Assignment) :
    Fintype.card (Receipt p U s n size) ≤
      Weighted.Budget.count (Fintype.card Ω) p U.limit s P.n n U.degree size := by
  unfold Receipt Stack Ledger
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,← Finset.sum_add_distrib]
  let X := upper U.limit (blockCount s P.n n U.degree size)
  have num : Fintype.card (CarrierSet U) * (p * X) ≤
      Weighted.Budget.count (Fintype.card Ω) p U.limit s P.n n U.degree size := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sets)
  refine (total _ ?_).trans num
  intro A
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_coe, Finset.card_powerset,Fintype.card_fin,targets_eq,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Weighted.Budget.inside A.property _)
  exact Nat.add_le_add (propagations A.val s n) le_rfl

theorem tariff_le {p : ℕ} {U : P.Assignment} {s n : ℕ} {size : ℕ → ℕ}
    (i : Receipt p U s n size) :
    tariff bound i ≤ upper U.limit (blockDegree P.n U.degree bound) := by
  cases i with
  | inl i =>
    apply le_trans _ (Weighted.Budget.inside i.1.property _)
    change price U i.1.val ≤ _
    rw [price,entry_card]
    exact Nat.le_add_right _ _
  | inr i =>
    apply le_trans _ (Weighted.Budget.inside i.1.property _)
    change targetPrice U bound i.1.val ≤ _
    rw [targetPrice,entry_card]
    exact Nat.le_add_left _ _

theorem charge_le (U : P.Assignment) :
    charge p U s n size bound ≤
      bill (Fintype.card Ω) p U.limit s P.n n U.degree size bound := by
  unfold charge
  refine (total _ (fun i ↦ Nat.mul_le_mul_left _ (tariff_le bound i))).trans ?_
  exact Nat.mul_le_mul_right _ (receipt_le s n p size U)

theorem affordable_of_bound
    (h : cost P.a + (fees P.common +
      bill (Fintype.card Ω) M.count U.limit s P.n n U.degree size bound) < P.grid.card) :
    M.Affordable s n size bound :=
  lt_of_le_of_lt (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
    (charge_le s n M.count size bound U))) h

end WeightedCube.Carrier.Plan.Assignment.Partition

end
