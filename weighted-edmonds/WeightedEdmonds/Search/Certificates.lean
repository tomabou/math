import WeightedEdmonds.Scaling.Schedules
import WeightedEdmonds.Search.Cover

/-!
# Budget for restarts and ordinary moves

A strict improvement resets the pooled scores. All other successful
trials decrease the number of unmet mixed-minor tests. The clock is
for the proof only. A fixed polynomial upper bound supplies all fuel.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω α ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ] [Fintype α]
    [Fintype ι] [LinearOrder Ω] [Fintype Ω] (P : Plan Ω K Γ k α ι) (D : ℕ) {N : ℕ}

namespace Sheet

variable (x y : Sheet Ω K α N) (H : P.Prices)

def timeLeft :=
  H.budget x.anchor * (workload P D N + 1) + (missing P D x).card

def Healthy (fuel : ℕ) :=
  Valid P x ∧ (Fixed P D x ∨ timeLeft P D x H < fuel)

omit [Fintype Ω] in
theorem initial (a : State Ω K α) (ha : P.Legal a) {c w fuel : ℕ}
    (hc : H.capacity ≤ c) (hw : workload P D N ≤ w) (hf : (c+1)*(w+1) ≤ fuel) :
    Healthy P D (start N a) H fuel := by
  refine ⟨valid_start P _ _ ha,Or.inr ?_⟩
  unfold timeLeft
  apply lt_of_lt_of_le _ hf
  have he := (missing_le P D (start N a)).trans hw
  have h₀ : H.budget (start N a).anchor ≤ c := (Nat.sub_le ..).trans hc
  have h₁ := Nat.mul_le_mul h₀ (Nat.succ_le_succ hw)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_lt_add_of_le_of_lt h₁ (Nat.lt_succ_of_le he)

omit [Fintype Ω] in
theorem jump_lt (hx : Valid P x) (h : Jump P x y) :
    Valid P y ∧ timeLeft P D y H < timeLeft P D x H := by
  obtain ⟨hy,h₁,h₂⟩ := jump_valid P x y hx h
  have hcap := H.bounded y.anchor
  have hlt := H.increase _ _ hy.first h₁ h₂
  have hb : H.budget y.anchor + 1 ≤ H.budget x.anchor := by
    unfold Plan.Prices.budget
    omega
  refine ⟨hy,?_⟩
  unfold timeLeft
  apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hb)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le (missing_le P D y)) _

variable [Infinite k] (small : ∀ i, (P.a i).count ≤ P.width)

include small in
theorem move_lt (hx : Valid P x) (hq : Quiet P x) (h : Move P D x y) :
    Valid P y ∧ timeLeft P D y H < timeLeft P D x H := by
  obtain ⟨j,R,w,hw,hwin,rfl⟩ := h
  have hs := still_of_quiet P x hx hq small
  refine ⟨valid_win P D x hx hs j R w hw hwin,?_⟩
  exact Nat.add_lt_add_left (progress_lt P D x _ hwin.2.2.2) _

include small in
theorem next {fuel : ℕ} (hx : Healthy P D x H (fuel+1)) (h : Step P D x y) :
    Healthy P D y H fuel := by
  rcases h with hj|⟨hq,hm⟩|⟨hf,rfl⟩
  · obtain ⟨hy,hlt⟩ := jump_lt P D x y H hx.1 hj
    have hb := hx.2.resolve_left (fun h ↦ h.1 ⟨_,hj⟩)
    exact ⟨hy,Or.inr (hlt.trans_le (Nat.le_of_lt_succ hb))⟩
  · obtain ⟨hy,hlt⟩ := move_lt P D x y H small hx.1 hq hm
    have hb := hx.2.resolve_left (fun h ↦ h.2 ⟨_,hm⟩)
    exact ⟨hy,Or.inr (hlt.trans_le (Nat.le_of_lt_succ hb))⟩
  · exact ⟨hx.1,Or.inl hf⟩

include small in
theorem final (hx : Healthy P D x H 0) (hz : extra P D N < P.grid.card) :
    Valid P x ∧ Still P x ∧ Complete P D x :=
  ⟨hx.1,fixed_complete P D x hx.1 (hx.2.resolve_right (Nat.not_lt_zero _)) small hz⟩

end Sheet
end ValueSearch

end

/-!
# The anchor itself has the correct global profile

A numerical comparison point meeting the hidden tests need not be found.
Any such point suffices to prove the desired equality at the anchor.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω α ι β : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ] [Fintype α]
    [Fintype ι] [LinearOrder Ω] [Fintype Ω] (P : Plan Ω K Γ k α ι)

variable [Algebra k K] (data : P.ConstantData k) (x y : State Ω K α)

include data in
theorem entire_le (hx : P.Legal x) (hy : P.Legal y)
    (A : Finset Ω) (t : K) (f : MvPolynomial (Rows A P.n ⊕ A) K) :
    norm P.u (aeval (noisy (samples A Finset.univ P.n x.center P.p) t) f) ≤
    norm P.u (aeval (noisy (samples A Finset.univ P.n y.center P.p) t) f) := by
  let v : Ω → P.u.integer := fun i ↦ ⟨x.center i - y.center i,
    P.u.integer.sub_mem (data.center_bound hx i) (data.center_bound hy i)⟩
  have he : moved P.u y.center v = x.center := by
    funext i
    simp [moved,v]
  have hm := move_tuple P.u A Finset.univ Finset.univ P.n y.center P.p v
    (Finset.Subset.refl _) (fun i hi ↦ (hi (Finset.mem_univ _)).elim)
  rw [he] at hm
  rw [← hm]
  exact noisy_le _ _ _ _

variable [Fintype β] (U : P.Assignment) {L : P.ListOfTests β}

include data in
theorem reflect_full (h : Plan.ComparisonPoints L x y)
    (A : Finset Ω) (hA : A.card ≤ U.limit) (hy : U.Full y A) :
    U.Full x A := by
  intro t ht f
  have hs := h.stable (U.idx A) t ht
  unfold Observer.scalar at hs
  rw [U.covers A hA,← h.same] at hs
  rw [← h.same,← hs,hy t ht f]
  exact (entire_le P data y x h.last h.frozen A t f).antisymm
    (entire_le P data x y h.frozen h.last A t f)

end ValueSearch

end

/-!
# Interface with the stored-table controller

The older guide is used only to prove the correctness of the output.
The run itself sees the degree and count limits, initial guards and
the ordinary/mixed scores.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open WScaling.Change WScaling.Change.Search WSlope.Global WScaling.Interface
open WeightedCube.Carrier
open scoped Classical

variable {K k Γ α ι β I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype β] [Fintype I] [DecidableEq k] [DecidableEq I]
    [Algebra k K] {n a d : ℕ} {f : I → WSlope.Test (Local a d) k}
    {b : Stored n a d (Rows f) k}
    {P : Plan (Fin n) K Γ k α ι} {T : K}
    {l : Series P.r T} {U : P.Assignment} {L : P.ListOfTests β}
    {x : State (Fin n) K α} (G : Guide f b l L U x)

include G in
theorem clock_bound :
    ∃ H : P.Prices, H.capacity ≤ P.scoreBound b.prec := by
  have hh := P.series_profile G.constants T b.prec G.scale (pad G.layers) G.near
  obtain ⟨H,hH⟩ := P.finite_prices _ hh
  exact ⟨H,hH.trans (P.capacity_le k T b.prec)⟩

end ValueSearch

end

/-!
# Retaining the a priori degree of the hidden list

This version of the assembly proof keeps the pointwise degree bound
through the comparison argument. The input of numerical selections
is the bound, never the list obtained by classical choice.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open WeightedCube.Carrier.Plan WeightedCube.Carrier.Plan.Assignment
open WeightedCube.Carrier.Plan.Assignment.Partition
open scoped Classical

variable {Ω K Γ k α ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]
    {P : Plan Ω K Γ k α ι} {U : P.Assignment} (M : U.Partition)
    (s n : ℕ) (j size bound : ℕ → ℕ)
    [Algebra k K]

open Weighted.Budget

theorem prepare_bounded
    (data : P.ConstantData k) (hp : norm P.u P.p ≤ 1)
    (hj : Monotone j) (hs : 0 < s)
    (deep : j (Weighted.Falling.Rows.model (P.n+1) s j U.testBound hj).depth ≤ U.limit)
    (grow : ∀ i, j i + j i < j (i+1)) (hd : Monotone U.degree)
    (degrees : ∀ A : Finset Ω, A.card ≤ U.limit →
      Weighted.Chart.testDegree (Fintype.card (Slot.Entry (n := P.n) A)) P.n ≤ U.degree A.card)
    (small : ∀ i, (P.a i).count ≤ P.width)
    (enough : M.Affordable s n size bound)
    (prep : M.Prepared s n) (need : M.Requested j size bound) :
    ∃ B : P.ListOfTests (Receipt M.count U s n size),
      (∀ x, P.Legal x → P.Terminal x → ∀ i,
        (B.tests x i).f.totalDegree ≤ upper U.limit (blockDegree P.n U.degree bound)) ∧
      ∀ z y, ComparisonPoints B z y →
        ∃ w : Weighted.Falling.Rows.Data (P.n+1) s Ω U.testBound,
          w.P = M.count ∧ (U.problem y).Checks (Weighted.Falling.Rows.sample hj w) := by
  choose Z hZ using M.arrange s n j size bound prep need grow hd degrees
  have ok : ∀ x, P.Legal x → P.Terminal x →
      cost P.a + (fees P.common + ∑ i, P.n * (Z x i).f.totalDegree) < P.grid.card := by
    intro x hx ht
    apply lt_of_le_of_lt _ enough
    exact Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
      (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ((hZ x hx ht).1 i)))
  let B : P.ListOfTests (Receipt M.count U s n size) := ⟨Z,small,ok⟩
  have hB : M.LocalLists s B j := by
    intro E H _ _ _ _ _ _ _ D x y h
    obtain ⟨hW,cert⟩ := (hZ x h.frozen h.first).2 y h.auxiliary h D
    exact ⟨M.transfer_of_watched h D data s hd degrees hW,cert⟩
  obtain ⟨E,fE,aE,H,fH,aH,cH,⟨D⟩⟩ := Independent.exists_points k Ω P.n
  letI : Algebra k H := ((algebraMap E H).comp (algebraMap k E)).toAlgebra
  letI : IsScalarTower k E H := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  refine ⟨B,fun x hx ht i ↦ ((hZ x hx ht).1 i).trans (tariff_le bound i),?_⟩
  intro x y h
  obtain ⟨low,adv,cert⟩ := M.uniform_of_lists s B hs hB E H D x y h
  exact M.prepare B data hj s D hp deep grow hd degrees x y h low adv cert

end ValueSearch

end

/-!
# A bounded guide extracted from prepared guards
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open WeightedCube.Carrier.Plan WeightedCube.Carrier.Plan.Assignment
open WeightedCube.Carrier.Plan.Assignment.Partition
open WScaling.Polynomial WScaling.Change WScaling.Change.Search WSlope.Global WScaling.Interface
open Weighted.Budget
open scoped Classical

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Algebra k K] {u : Valuation K Γ} {r : Data u k} {T : K} {n d a prec : ℕ}
    {R : Layout n d K k} {l : Series r T} {q : Family n prec k}
    {hq : PerDegree d q} {ha : algebraMap k K = l.base} {hp : 0 < prec}

structure Pooled (R : Layout n d K k) (l : Series r T) (q : Family n prec k)
    (hq : PerDegree d q) (ha : algebraMap k K = l.base) (hp : 0 < prec) (a : ℕ) where
  s : ℕ
  size : ℕ
  counts : ℕ → ℕ
  degrees : ℕ → ℕ
  positive : 0 < s
  j : ℕ → ℕ
  mono : Monotone j
  large : (Weighted.Falling.Rows.model (d+1) s j
    (R.assign l q hq hp).testBound mono).cutoff ≤ R.width
  deep : j (Weighted.Falling.Rows.model (d+1) s j
    (R.assign l q hq hp).testBound mono).depth ≤ R.limit
  cover : a+1 ≤ j 0
  grow : ∀ i, j i + j i < j (i+1)
  increasing : Monotone R.B
  prepared : (R.mesh l q hq ha hp).Prepared s size
  enough : (R.mesh l q hq ha hp).Affordable s size counts degrees
  requests : (R.mesh l q hq ha hp).Requested j counts degrees

variable (Z : Pooled R l q hq ha hp a)

abbrev Pooled.Items (Z : Pooled R l q hq ha hp a) :=
  Partition.Receipt (R.height.factorial*prec) (R.assign l q hq hp) Z.s Z.size Z.counts

theorem Pooled.item_count (Z : Pooled R l q hq ha hp a) :
    Fintype.card Z.Items ≤
      Weighted.Budget.count n (R.height.factorial*prec) R.limit Z.s d Z.size R.B Z.counts := by
  have h := Partition.receipt_le Z.s Z.size (R.height.factorial*prec) Z.counts
    (R.assign l q hq hp)
  rw [Fintype.card_fin] at h
  exact h

def degreeCap := upper R.limit (blockDegree d R.B Z.degrees)

def unitCount :=
  R.height.factorial * upper R.limit (blockCount Z.s d Z.size R.B Z.counts)

theorem items_bound :
    Fintype.card Z.Items ≤ (n+1)^R.limit * prec * unitCount Z := by
  apply Z.item_count.trans
  rw [Weighted.Budget.count,unitCount]
  exact le_of_eq (by ac_rfl)

variable [Fintype I] [DecidableEq k] [DecidableEq I]
    {f : I → WSlope.Test (Local a d) k} {b : Stored n a d (WScaling.Change.Rows f) k}

theorem bounded_guide {q : Family n b.prec k} {hq : PerDegree d q} {hp : 0 < b.prec}
    (Z : Pooled R l q hq ha hp a) (he : Evaluates q (recall b).sample) :
    ∃ L : (R.plan (l.ramified R.height) q hq).ListOfTests Z.Items,
      (∀ x, (R.plan (l.ramified R.height) q hq).Legal x →
        (R.plan (l.ramified R.height) q hq).Terminal x →
          ∀ i, (L.tests x i).f.totalDegree ≤ degreeCap Z) ∧
      Nonempty (Guide f b (l.ramified R.height) L (R.assign l q hq hp)
        (R.initial (l.ramified R.height))) := by
  let M := R.mesh l q hq ha hp
  let data := R.constant (l.ramified R.height) q hq ha
  have hi := M.input_integral data (T^(2*R.height.factorial)) b.prec rfl (pad q) (by
    change Weighted.Gauss.norm u (truncated (T^(2*R.height.factorial)) q -
      truncated (T^(2*R.height.factorial)) q) ≤ _
    rw [sub_self]
    exact ((Gauge.ofVal u).poly (Fin n)).zero.le.trans zero_le')
  obtain ⟨L,hL,works⟩ := prepare_bounded M Z.s Z.size Z.j Z.counts Z.degrees
    data hi Z.mono Z.positive Z.deep Z.grow Z.increasing (R.assign_degrees l q hq hp)
    R.small Z.enough Z.prepared Z.requests
  have h0 := (Z.mono (Nat.zero_le _)).trans Z.deep
  refine ⟨L,hL,⟨⟨R.window (l.ramified R.height) ha q hq he,
    R.legal (l.ramified R.height) q hq, d+1,Z.s,(R.assign l q hq hp).testBound,
    Z.j,Z.mono,Z.large,Z.deep,Z.cover,Z.grow,?_,M.last _ h0,works⟩⟩⟩
  intro A hA
  exact R.assign_degrees l q hq hp A (hA.trans h0)

end ValueSearch

end

/-!
# Uniform size, step-count and grid-width bounds for the pooled controller

All formulas depend only on the ambient dimension n, current precision
prec, and fixed parameters. The values taken by any coefficient play no
role in the size of the arrays or the number of rounds.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier Weighted.Budget
open WScaling.Polynomial WScaling.Change WScaling.Change.Search WSlope.Global WScaling.Interface
open scoped Classical

def rowsLimit (d L D : ℕ) := upper L (fun t ↦ ((d+1)^t+t+D).choose D)

def copies (n prec L d D units : ℕ) :=
  ((n+1)^L * prec * units) * rowsLimit d L D + 1

def attempts (n L d D N : ℕ) :=
  (L+1)*(n+1)^L * (2*(N+1))^(rowsLimit d L D)

def tailBill (n prec L d D units : ℕ) :=
  (attempts n L d D (copies n prec L d D units) + 1) * (d*D)

def maxSteps (n prec L d D units height : ℕ) :=
  ((L+1)*(n+1)^L * (prec*height+1) + 1) *
    (attempts n L d D (copies n prec L d D units) + 1)

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n d a prec : ℕ}

private theorem cards {I : Type} (a b : Fintype I) :
    @Fintype.card I a = @Fintype.card I b := by rw [Subsingleton.elim a b]

theorem rows_eq (K : Type) [Field K] (A : Finset (Fin n)) (d D : ℕ) :
    Fintype.card (standardObserver K d A D).J =
      ((d+1)^A.card + A.card + D).choose D := by
  rw [standard_rows]
  have he : Fintype.card (WeightedCube.Carrier.Rows A d ⊕ A) = (d+1)^A.card + A.card :=
    Plan.Assignment.entry_card d A
  rw [← he]
  apply congrArg (fun n ↦ (n+D).choose D)
  exact cards _ _

variable [Algebra k K] (R : Layout n d K k) (l : Series r T)
    (q : Family n prec k) (hq : PerDegree d q)

theorem rows_le (D : ℕ) (i : Slots n R.limit) :
    Fintype.card (wide (R.plan l q hq) D i).J ≤ rowsLimit d R.limit D := by
  change Fintype.card (standardObserver K d (cuts i) D).J ≤ _
  rw [rows_eq]
  exact inside (cuts_le i) (fun t ↦ ((d+1)^t+t+D).choose D)

theorem workload_le (D N : ℕ) :
    workload (R.plan l q hq) D N ≤ attempts n R.limit d D N :=
  (workload_bound _ _ (rows_le R l q hq D)).trans
    (Nat.mul_le_mul_right _ (slots_bound n R.limit))

theorem tokens_le :
    (R.plan l q hq).scoreBound prec ≤
      (R.limit+1)*(n+1)^R.limit * (prec*R.height+1) := by
  have he : ∀ i, (R.plan l q hq).productLength i ≤ R.height := by
    intro i
    change Fintype.card (standardObserver K d (cuts i) (R.B (cuts i).card)).J *
      R.B (cuts i).card ≤ _
    rw [rows_eq]
    exact R.cap _ (cuts_le i)
  exact (price_count _ he prec).trans (Nat.mul_le_mul_right _ (slots_bound n R.limit))

theorem paid_extra (U : Blueprint n d K) (g : Guard n k) (Y : Finset k)
    (hy : U.firstCost g < Y.card) (D units : ℕ)
    (h : U.firstCost g + tailBill n prec U.limit d D units < Y.card) :
    extra ((U.install g Y hy).plan l q hq) D (copies n prec U.limit d D units) < Y.card := by
  let N := copies n prec U.limit d D units
  rw [extra]
  change _ + (fees (g.requests l) + _) < _
  rw [Guard.fees,← Nat.add_assoc]
  apply lt_of_le_of_lt _ h
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (workload_le _ _ _ _ D N))

theorem grid_covers {D N : ℕ} (h : extra (R.plan l q hq) D N < R.grid.card) :
    d*D < R.grid.card := by
  apply lt_of_le_of_lt _ h
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

omit [Algebra k K] in
theorem grid_observer (i : Slots n R.limit) : d*R.B (cuts i).card < R.grid.card := by
  have h := R.enough i
  apply lt_of_le_of_lt _ h
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  change d*R.B (cuts i).card ≤ Fintype.card
    (standardObserver K d (cuts i) (R.B (cuts i).card)).J * (d*R.B (cuts i).card)
  rw [rows_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left ..))

variable {R l q hq} {ha : algebraMap k K = l.base} {hp : 0 < prec}
    (Z : Pooled R l q hq ha hp a)

theorem room :
    Fintype.card Z.Items * rowsLimit d R.limit (degreeCap Z) <
      copies n prec R.limit d (degreeCap Z) (unitCount Z) :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (items_bound Z))

end ValueSearch

end

/-!
# Every ordering of one observed set gives a valid sparse chart

The earlier assignment may use an arbitrary enumeration of a finite set.
The numerical controller can instead look up exactly the tuple it is given.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial WeightedCube.Carrier
open WScaling.Polynomial WScaling.Change WScaling.Change.Search WSlope.Global WScaling.Interface
open scoped Classical

variable {K k Γ α ι β I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype β] [Fintype I] [DecidableEq k] [DecidableEq I]
    [Algebra k K] {n a d : ℕ} {f : I → WSlope.Test (Local a d) k}
    {b : Stored n a d (WScaling.Change.Rows f) k}
    {P : Plan (Fin n) K Γ k α ι} {T : K} {l : Series P.r T}
    {U : P.Assignment} {L : P.ListOfTests β}
    {x y : State (Fin n) K α} (G : Guide f b l L U x)

omit [DecidableEq k] [Algebra k K] in
theorem aliases (hy : P.Legal y) (ht : P.Terminal y)
    (small : ∀ i, (P.a i).count ≤ P.width)
    (A : Finset (Fin n)) (hA : A.card ≤ U.limit) (i : α) (hi : (P.a i).A = A)
    (hf : U.Full y A) :
    ∀ t : K, P.u P.s ≤ P.u t → ∀ g : MvPolynomial (WeightedCube.Carrier.Rows A P.n ⊕ A) K,
      Weighted.Gauss.norm P.u (aeval (Weighted.Gauss.noisy
        (samples A (y.refs i) P.n y.center P.p) t) g) =
      Weighted.Gauss.norm P.u (aeval (Weighted.Gauss.noisy
        (samples A Finset.univ P.n y.center P.p) t) g) := by
  intro t h g
  have hp := P.terminal_observation y ht i (y.refs (U.idx A))
    ((hy.size _).trans (small _)) t h
  have hq := P.terminal_observation y ht (U.idx A) (y.refs i)
    ((hy.size i).trans (small i)) t h
  unfold Observer.scalar at hp hq
  rw [hi] at hp
  rw [U.covers _ hA] at hq
  exact ((hq g).antisymm (hp g)).trans (hf _ h g)

def specific (a : ℕ) (θ : Fin n → k)
    (R : (j : ℕ) → Block j (Fin n) → Finset (Fin n)) : Setting n k :=
  ⟨fun j e ↦ frozen (if j ≤ a+1 then R j e else ∅),θ⟩

variable [Infinite k] (R : (j : ℕ) → Block j (Fin n) → Finset (Fin n)) (θ : Fin n → k)

include G in
theorem specific_correct (hy : P.Legal y) (ht : P.Terminal y)
    (he : l.base ∘ θ = y.center)
    (hc : ∀ j ≤ a+1, ∀ e : Block j (Fin n), ∃ i : α,
      (P.a i).A = labels e ∧ R j e = y.refs i)
    (hf : ∀ A : Finset (Fin n), A.card ≤ a+1 → U.Full y A) :
    Outcome f b (specific a θ R) := by
  have hd := G.degree
  subst d
  refine ⟨?_,?_⟩
  · intro j e
    let S := if j ≤ a+1 then R j e else ∅
    have hz : ((specific a θ R).freeze j e)ᶜ = (S : Set (Fin n)) := by
      simp [specific,S,frozen]
    rw [Fintype.card_congr (Equiv.setCongr hz)]
    apply (Fintype.card_coe S).le.trans
    by_cases hj : j ≤ a+1
    · obtain ⟨i,hi,hr⟩ := hc j hj e
      have h := hy.size i
      unfold Observer.count at h
      rw [hi,WScaling.Change.Search.count] at h
      rw [show S = R j e from if_pos hj,hr]
      exact h
    · simp [S,hj]
  · intro F p v hv
    have hs : T ^ v.prec = P.s := by
      rw [hv.2.2.1.stored.2.1,zpow_natCast,G.scale]
    intro j hj e
    obtain ⟨i,hi,hr⟩ := hc j hj e
    apply ((Time.model k).balanced_iff hv.2.1 hv.1 hv.2.2.2 P.hn e (axes_pin _ _)).mpr
    simp only [specific,if_pos hj,hr]
    apply from_endpoint l hv.2.1 hv.1 hv.2.2.2 e _ θ P.p (by rw [hs]; exact G.close hv)
    have hA : (labels e).card ≤ a+1 := by rwa [card_labels]
    have hB := ((hA.trans G.cover).trans ((G.mono (Nat.zero_le _)).trans G.deep))
    rw [he]
    exact aliases hy ht L.small _ hB i hi (hf _ hA) _ (by rw [hs])

include G in
theorem pooled_specific {D H N : ℕ} (z : Sheet (Fin n) K α N)
    (prices : P.Prices) (hz : Sheet.Healthy P D z prices 0)
    (hgrid : extra P D N < P.grid.card) (hrows : ∀ i, Fintype.card (wide P D i).J ≤ H)
    (hd : ∀ a, P.Legal a → P.Terminal a → ∀ i, (L.tests a i).f.totalDegree ≤ D)
    (hN : Fintype.card β * H < N)
    (he : l.base ∘ θ = z.anchor.center)
    (hc : ∀ j ≤ a+1, ∀ e : Block j (Fin n), ∃ i : α,
      (P.a i).A = labels e ∧ R j e = z.anchor.refs i) :
    Outcome f b (specific a θ R) := by
  obtain ⟨hv,hs,ht⟩ := Sheet.final P D z prices L.small hz hgrid
  obtain ⟨j,h⟩ := Sheet.comparison P D z hv ht hrows L hs (hd _ hv.first hs.1) hN
  obtain ⟨w,hw,hw'⟩ := G.prepare _ _ h
  have hr := U.ready _ h.terminal (Weighted.Falling.Rows.sample G.mono w) G.deep hw'
  apply specific_correct G R θ hv.first hs.1 he hc
  intro A hA
  have ha := hA.trans G.cover
  have hb := ha.trans ((G.mono (Nat.zero_le _)).trans G.deep)
  have hf := U.full G.mesh (z.slot j) h.last G.mono w hw hr G.large G.grow A ha (G.degrees A ha)
  exact reflect_full P G.constants _ _ U h A hb hf

end ValueSearch

end

/-!
# The sampled entries as ordinary polynomials in the parameter

The coefficient formula below avoids arithmetic over a valued field.
It also bounds the number of coefficients that need to be stored.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier WeightedCube.Table
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical
attribute [local instance] testFinite

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {res : Data u k} {T : K} {n d prec : ℕ}
    (A : Finset (Fin n)) (b : Fin n → k) (q : Family n prec k)

def polRows (d : ℕ) :=
  data A d (Polynomial.C ∘ b) (assemble q)

theorem polRows_sum (a : WeightedCube.Carrier.Rows A d) :
    polRows A b q d (.inl a) =
      ∑ i : Fin (prec+1),
        Polynomial.C (data A d b (WScaling.Change.Search.pad q i) (.inl a)) *
          Polynomial.X ^ i.val := by
  change coeff (exponent A d a) (localize (active A) (Polynomial.C ∘ b) (assemble q)) = _
  rw [assemble,map_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  have hm (z : Polynomial k) : localize (active A) (Polynomial.C ∘ b) (C z) = C z :=
    eval₂Hom_C _ _ _
  rw [hm,coeff_C_mul,← map_localize,coeff_map,mul_comm]
  rfl

theorem polRows_coeff (a : WeightedCube.Carrier.Rows A d) (j : ℕ) :
    (polRows A b q d (.inl a)).coeff j =
      if h : j < prec then data A d b (q ⟨j,h⟩) (.inl a) else 0 := by
  rw [polRows_sum,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : j < prec
  · rw [Finset.sum_eq_single (⟨j,by omega⟩ : Fin (prec+1))]
    · simp [WScaling.Change.Search.pad,h]
    · intro i _ hi
      exact if_neg (fun e ↦ hi (Fin.ext e.symm))
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    split
    · next h' =>
      have he : ¬ i.val < prec := by omega
      rw [WScaling.Change.Search.pad,dif_neg he]
      change coeff (exponent A d a) (localize (active A) b 0) = 0
      rw [map_zero,coeff_zero]
    · rfl

theorem polRows_degree (a : WeightedCube.Carrier.Rows A d) :
    (polRows A b q d (.inl a)).natDegree ≤ prec := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [polRows_coeff,dif_neg (not_lt_of_ge hj.le)]

variable [Algebra k K] (l : Series res T) (ha : algebraMap k K = l.base)

include ha in
theorem polRows_eval :
    l.eval ∘ polRows A b q d = data A d (l.base ∘ b) (truncated T q) := by
  rw [polRows,WeightedCube.Carrier.map_data,truncated,combination_eq l ha]
  have h : l.eval ∘ (Polynomial.C ∘ b) = l.base ∘ b := funext (fun _ ↦ l.eval_C _)
  rw [h]

variable {t B : ℕ}

omit [Algebra k K] in
theorem powers_eval (v : Port t d B → Wire t d → Polynomial k) :
    l.eval (powersMatrix v).det = (powersMatrix (fun i j ↦ l.eval (v i j))).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change l.eval (∏ h, v j h ^ (i.val h)) = ∏ h, l.eval (v j h) ^ (i.val h)
  rw [map_prod]
  exact Finset.prod_congr rfl (fun _ _ ↦ map_pow ..)

end ValueSearch

end

/-!
# The literal matrix of univariate polynomials

A fixed assignment chooses one grid displacement and one grid perturbation
for each column of the matrix. Numeric columns read an existing center.
Other columns read a sparse displacement of the anchor.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical
attribute [local instance] testFinite

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {res : Data u k} {T : K} {n d prec t w B g : ℕ}
    {A R : Finset (Fin n)} (a : Fin t ≃ A) (r : Fin w ≃ R)
    (b : Fin n → k) (q : Family n prec k) (node : Fin g → k)

def put (v : Fin w → k) : Fin n → k := b + extend R (v ∘ r.symm)

theorem put_sum (v : Fin w → k) (i : Fin n) :
    put r b v i = b i + ∑ j, if (r j).val = i then v j else 0 := by
  unfold put
  rw [Pi.add_apply]
  apply congrArg (b i + ·)
  by_cases hi : i ∈ R
  · rw [Finset.sum_eq_single (r.symm ⟨i,hi⟩)]
    · simp [extend,hi]
    · intro j _ hj
      exact if_neg (fun h ↦ hj (r.eq_symm_apply.mpr (Subtype.ext h)))
    · simp
  · rw [extend_out _ _ _ hi]
    exact (Finset.sum_eq_zero (fun j _ ↦ if_neg
      (fun h : (r j).val = i ↦ hi (h ▸ (r j).property)))).symm

def location (z : Option (Fin n → k)) (c : Cell t w d B → Fin g) (j : Port t d B) :=
  z.getD (put r b (fun v ↦ node (c (j,.inl v))))

def numeric (z : Port t d B → Option (Fin n → k)) (c : Cell t w d B → Fin g) :=
  powersMatrix (fun j i ↦
    polRows A (location r b node (z j) c j) q d (wire d a i) +
      Polynomial.X^prec * Polynomial.C (node (c (j,.inr i))))

variable (l : Series res T)

theorem put_after (v : Fin w → k) :
    after u R (l.base ∘ b) (l.constants ∘ v ∘ r.symm) = l.base ∘ put r b v := by
  funext i
  by_cases hi : i ∈ R <;> simp [put,WeightedCube.Carrier.after,moved,extend,hi]
  rfl

theorem put_cell (c : Cell t w d B → Fin g) (j : Port t d B) :
    after u R (l.base ∘ b) (l.constants ∘ node ∘
      (number K d B g a r c (port K d B a j)).1) =
      l.base ∘ put r b (fun v ↦ node (c (j,.inl v))) := by
  rw [← put_after]
  apply congrArg (after u R (l.base ∘ b))
  funext i
  obtain ⟨m,rfl⟩ := r.surjective i
  simp only [Function.comp_apply,first_cell,Equiv.symm_apply_apply]

variable [Algebra k K] (ha : algebraMap k K = l.base)

include ha in
theorem pick_number (z : Option (Fin n → k))
    (c : Cell t w d B → Fin g) (j : Port t d B) (i : Wire t d) :
    pick R (l.base ∘ b) (truncated T q) (T^prec) l.constants node A
      (z.map (fun x ↦ l.base ∘ x)) (number K d B g a r c (port K d B a j)) (wire d a i) =
    l.eval (polRows A (location r b node z c j) q d (wire d a i) +
      Polynomial.X^prec * Polynomial.C (node (c (j,.inr i)))) := by
  rw [map_add,map_mul,map_pow,l.eval_X,l.eval_C,
    ← Function.comp_apply (f := l.eval) (g := polRows A _ _ d),polRows_eval A _ _ l ha]
  cases z with
  | none =>
    simp only [Option.map_none,pick,look,put_cell,second_cell,location,Option.getD_none]
    rfl
  | some x =>
    simp only [Option.map_some,pick,second_cell,location,Option.getD_some]
    rfl

include ha in
theorem numeric_det (z : Port t d B → Option (Fin n → k))
    (z' : (standardObserver K d A B).J → Option (Fin n → K))
    (hz : ∀ j, z' (port K d B a j) = (z j).map (fun x ↦ l.base ∘ x))
    (c : Cell t w d B → Fin g) :
    (sampleMatrix (standardObserver K d A B) R (l.base ∘ b) (truncated T q) (T^prec)
      l.constants node z' (number K d B g a r c)).det = l.eval (numeric a r b q node z c).det := by
  rw [sampleMatrix,numbered_det a,numeric,powers_eval]
  apply congrArg (fun v : Port t d B → Wire t d → K ↦ (powersMatrix v).det)
  funext j i
  rw [hz]
  exact pick_number a r b q node l ha _ c j i

end ValueSearch

end

/-!
# Tests using comparisons of univariate polynomials only

Both a comparison and a mask use the same matrix routine. Valuations
appear here through the series evaluator, whose comparison is realized
by scanning the finite list of coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical
attribute [local instance] testFinite

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {res : Data u k} {T : K} {n prec t w w' g N : ℕ}
    {A R R' : Finset (Fin n)} (d B : ℕ) (a : Fin t ≃ A) (r : Fin w ≃ R)
    (b : Fin n → k) (q : Family n prec k) (node : Fin g → k)
    (l : Series res T) [Algebra k K] (ha : algebraMap k K = l.base)
    (hnod : Function.Injective node) (hd : 1 ≤ d) (hp : PerDegree d q)
    (hsize : d*B < g)

def basic (c : Cell t w d B → Fin g) := numeric a r b q node (fun _ ↦ none) c

include ha in
theorem ordinary_det (c : Cell t w d B → Fin g) :
    (ordinary (standardObserver K d A B) R (l.base ∘ b) (truncated T q) (T^prec)
      l.constants node (number K d B g a r c)).det = l.eval (basic d B a r b q node c).det :=
  numeric_det a r b q node l ha (fun _ ↦ none) (fun _ ↦ none) (fun _ ↦ rfl) c

include ha hnod hd hp hsize in
theorem compare_numeric (r' : Fin w' ≃ R') (b' : Fin n → k) :
    (standardObserver K d A B).score R (l.base ∘ b) (truncated T q) (T^prec) u ≤
      (standardObserver K d A B).score R' (l.base ∘ b') (truncated T q) (T^prec) u ↔
    ∃ c', ∀ c, u (l.eval (basic d B a r b q node c).det) ≤
      u (l.eval (basic d B a r' b' q node c').det) := by
  rw [compare_iff _ _ _ _ _ l.constants node res l.lift hnod hd
    (truncated_degree _ hp) hsize (pow_ne_zero _ l.nz)]
  symm
  apply (number K d B g a r').exists_congr
  intro c'
  apply (number K d B g a r).forall_congr
  intro c
  rw [ordinary_det d B a r b q node l ha,ordinary_det d B a r' b' q node l ha]

def picked (y : Pool (Fin n) k N) (σ : Port t d B ↪ Fin N)
    (F : Finset (Port t d B)) (c : Cell t w d B → Fin g) :=
  numeric a r b q node (fun j ↦ if j ∈ F then some (y (σ j)) else none) c

def liftPool (y : Pool (Fin n) k N) (i : Fin N) := l.base ∘ y i

include ha in
theorem picked_det (y : Pool (Fin n) k N) (σ : Port t d B ↪ Fin N)
    (F : Finset (Port t d B)) (c : Cell t w d B → Fin g) :
    let h := pattern K d B N a (σ,F)
    (sampleMatrix (standardObserver K d A B) R (l.base ∘ b) (truncated T q) (T^prec)
      l.constants node (select (standardObserver K d A B) (liftPool l y) h.1 h.2)
      (number K d B g a r c)).det = l.eval (picked d B a r b q node y σ F c).det := by
  apply numeric_det a r b q node l ha
  intro j
  rw [pattern_apply]
  split <;> rfl

include ha hnod hd hp hsize in
theorem met_numeric (y : Pool (Fin n) k N) (σ : Port t d B ↪ Fin N)
    (F : Finset (Port t d B)) :
    let h := pattern K d B N a (σ,F)
    Met (standardObserver K d A B) R (l.base ∘ b) (truncated T q) (T^prec) u
      (liftPool l y) h.1 h.2 ↔
    ∃ c', ∀ c, u (l.eval (basic d B a r b q node c).det) ≤
      u (l.eval (picked d B a r b q node y σ F c').det) := by
  dsimp only
  rw [met_iff _ _ _ _ _ l.constants node res l.lift hnod hd
    (truncated_degree _ hp) hsize (pow_ne_zero _ l.nz)]
  symm
  apply (number K d B g a r).exists_congr
  intro c'
  apply (number K d B g a r).forall_congr
  intro c
  rw [ordinary_det d B a r b q node l ha,picked_det d B a r b q node l ha y σ F]

end ValueSearch

end
