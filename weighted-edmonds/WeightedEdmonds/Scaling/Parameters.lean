import WeightedEdmonds.Local.FiniteSets

/-
Extract the ordinary endpoint and the precise physical odd-frequency
certificates required by the high-position estimates. Descent is by
divisibility of attained orders, without taking roots in the field.
-/

noncomputable section
namespace WScaling.Change.Schedule
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface

variable {k I : Type} [Field k] [Fintype I] {n a d r H M P : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k}
    {f : I → WSlope.Test (Local a d) k} {x : Fin n → k}

theorem latest (r H j P M : ℕ) (hj : j ≤ M) :
    tick H P ((⟨r,Nat.lt_succ_self r⟩,⟨j,Nat.lt_succ_of_le hj⟩) : Samples r M) =
      2^r * min (2*j+1) (2*(H.factorial*P)) := by
  simp only [tick,frequency,Nat.mul_assoc]
  rcases le_total (2*j+1) (2*(H.factorial*P)) with h|h
  · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left _ h)]
  · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left _ h)]

variable (hc : Scheduled f F p s x H r M) (hm : H.factorial*s.prec.toNat ≤ M)

include hc hm in
theorem Scheduled.final_tick :
    WSlope.Global.Certified (canonical s.prec.toNat f) (stateAt F p s s.prec.toNat d x) := by
  have h := hc ((⟨r,Nat.lt_succ_self r⟩,⟨_,Nat.lt_succ_of_le hm⟩) : Samples r M)
  dsimp only at h
  rw [latest _ _ _ _ _ hm,min_eq_right (by omega),← Nat.mul_assoc 2 H.factorial,← Nat.mul_assoc] at h
  exact canonical_lower (frequency_pos H r) h

end WScaling.Change.Schedule

end

/-
Finite tests at all the selected calendar positions. Each position has
its own minimum order. The order is determined from one common list
of trial points and the numerical checks are consolidated jointly.
-/

noncomputable section
namespace WScaling.Change.Schedule
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface

variable {k I : Type} [Field k] [Fintype I] {n a d r H M P : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k}
    {f : I → WSlope.Test (Local a d) k} {x : Fin n → k}
    {Q : WScaling.Interface.Samples n P k}

theorem limit (P : ℕ) (f : I → WSlope.Test (Local a d) k) : Limit (canonical P f) P :=
  ⟨testDegree (WSlope.Raw.boxTests f),le_rfl,testDegree_bound _⟩

end WScaling.Change.Schedule

end

/-
Candidate lists simultaneously cover every calendar entry. The
unchanged low coefficient provides a probe for determining the loss
before the next numerical frame is formed. Trimming is a zero update
on the same restrictions with a coarser precision.
-/

noncomputable section
namespace WScaling.Change.Schedule
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface

variable {k I : Type} [Field k] [Fintype I] {n a d : ℕ}

def Existence (f : I → WSlope.Test (Local a d) k) (F : Poly n k) : Prop :=
  ∀ {p s}, Valid (terms F) p s → ∀ P, ∃ θ,
    WSlope.Global.Certified (canonical P f) (stateAt F p s P d θ)

end WScaling.Change.Schedule

end

/-
The search lift is obtained by padding the stored precision by one zero.
We only use it through its layers. They may themselves be represented
by the evaluation oracle of the old stored table.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface
open WeightedCube.Carrier.Spectrum

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n P : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k}

def pad (q : Family n P k) (i : Fin (P+1)) : Poly n k :=
  if h : i.val < P then q ⟨i.val,h⟩ else 0

def assemble (q : Family n P k) : Poly n (_root_.Polynomial k) :=
  ∑ i : Fin (P+1), C (_root_.Polynomial.X ^ i.val) *
    MvPolynomial.map _root_.Polynomial.C (pad q i)

theorem assemble_coeff (q : Family n P k) (i : Fin P) (m : Mon n) :
    (coeff m (assemble q)).coeff i.val = coeff m (q i) := by
  rw [assemble,coeff_sum,_root_.Polynomial.finset_sum_coeff]
  have he (j : Fin (P+1)) :
      (coeff m (C (_root_.Polynomial.X ^ j.val) *
        MvPolynomial.map _root_.Polynomial.C (pad q j))).coeff i.val =
      if i.val = j.val then coeff m (pad q j) else 0 := by
    rw [coeff_C_mul,coeff_map,mul_comm,_root_.Polynomial.coeff_C_mul_X_pow]
  simp_rw [he]
  rw [Finset.sum_eq_single i.castSucc]
  · simp [pad,i.isLt]
  · intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h.symm))
  · simp

theorem assemble_dvd (hs : Valid (terms F) p s) (P : ℕ) (m : Mon n) :
    _root_.Polynomial.X ^ P ∣ coeff m (assemble (current F p s.mu P)) -
      coeff m (WSlope.Param.lifted F p s.mu) := by
  rw [← WSlope.Param.lifted_layers hs]
  apply _root_.Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  have ht := assemble_coeff (WSlope.Param.layers P (WSlope.Param.lifted F p s.mu)) ⟨i,hi⟩ m
  rw [WSlope.Param.layers,WSlope.Param.layer_coeff] at ht
  rw [_root_.Polynomial.coeff_sub,ht,sub_self]

variable [Algebra k K]

theorem combination_eq (l : Series r T) (ha : algebraMap k K = l.base) (q : Family n P k) :
    WeightedCube.Carrier.combination (powers T P) (pad q) =
      MvPolynomial.map l.eval (assemble q) := by
  have he : l.eval.comp _root_.Polynomial.C = l.base := RingHom.ext l.eval_C
  simp only [WeightedCube.Carrier.combination,WeightedCube.Carrier.Spectrum.powers,assemble,map_sum,map_mul,map_C,map_pow,
    l.eval_X,map_map,ha,he]

theorem combination_close (l : Series r T) (ha : algebraMap k K = l.base)
    (hs : Valid (terms F) p s) (P : ℕ) :
    Weighted.Gauss.norm u
      (WeightedCube.Carrier.combination (powers T P) (pad (current F p s.mu P)) -
        profile T p s.mu (MvPolynomial.map l.base F)) ≤ u (T ^ P) := by
  rw [combination_eq l ha,← l.profile_lift hs]
  apply (Gauge.ofVal u).gauss_le.mpr
  intro m
  obtain ⟨g,hg⟩ := assemble_dvd hs P m
  rw [coeff_sub,coeff_map,coeff_map,← map_sub,hg,map_mul,map_pow,l.eval_X,
    Gauge.ofVal_apply,u.map_mul]
  exact mul_le_of_le_one_right zero_le' (l.eval_integral _)

end WScaling.Change.Search

end

/-
A concrete mesh field. Replace the original time parameter by the
(2H!)-th power of an auxiliary time parameter.  The old lift then lies
in a discrete subfield even if the characteristics divide the exponent.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss WScaling.Polynomial WSlope.Global WScaling.Interface

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n N : ℕ} (l : Series r T)

theorem Series.emb_value (x : Time.Q k) (hx : x ≠ 0) :
    ∃ a : ℤ, u (l.emb x) = u T ^ a := by
  obtain ⟨p,q,hq,rfl⟩ := Time.quotient x
  have hp : p ≠ 0 := fun h => hx (by rw [h,map_zero,zero_div])
  refine ⟨(p.natTrailingDegree : ℤ) - q.natTrailingDegree,?_⟩
  rw [map_div₀,l.emb_poly,l.emb_poly,Valuation.map_div,l.eval_order hp,l.eval_order hq,
    zpow_sub₀ (u.pos_iff.mpr l.nz).ne',zpow_natCast,zpow_natCast]

def Series.ramified (H : ℕ) : Series r (T ^ (2 * H.factorial)) where
  constants := l.constants
  lift := l.lift
  nz := pow_ne_zero _ l.nz
  small := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le' l.small (by have := Nat.factorial_pos H; omega)

theorem Series.mesh_discrete (H : ℕ) :
    Mesh.Discrete u (l.ramified H).emb.fieldRange H.factorial (u T) := by
  intro x hx hn
  obtain ⟨y,rfl⟩ := RingHom.mem_fieldRange.mp hx
  obtain ⟨a,ha⟩ := (l.ramified H).emb_value y (fun h => hn (by rw [h,map_zero]))
  refine ⟨a,?_⟩
  rw [ha,map_pow,zpow_mul,← Nat.cast_ofNat (R := ℤ) (n := 2),← Nat.cast_mul,zpow_natCast]

theorem Series.mem_base (a : k) : l.base a ∈ l.emb.fieldRange := by
  rw [← l.emb_base,RingHom.comp_apply]
  exact l.emb.mem_fieldRange_self _

theorem Series.over_eval (p : Poly n (_root_.Polynomial k)) :
    Over l.emb.fieldRange (MvPolynomial.map l.eval p) := by
  apply Over.of_coeff
  intro m
  rw [coeff_map,← l.emb_poly]
  exact l.emb.mem_fieldRange_self _

theorem Series.over_pad [Algebra k K] (ha : algebraMap k K = l.base) (q : WScaling.Interface.Family n N k) :
    Over l.emb.fieldRange (WeightedCube.Carrier.combination
      (WeightedCube.Carrier.Spectrum.powers T N) (Search.pad q)) := by
  rw [Search.combination_eq l ha]
  exact l.over_eval _

end WScaling.Change

end

/-
The terminal numerical center gives a k-valued origin.  Its reference
sets become the free coordinates in the actual scan controller.  The
arity and degree bounds on each such set are preserved exactly.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global
open scoped Classical

variable {K k Γ α ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] {n a d : ℕ}
    {P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι} {T : K}
    (U : P.Assignment) (l : Series P.r T)
    (y : WeightedCube.Carrier.State (Fin n) K α)

theorem count (b : ℕ) (e : Block b (Fin n)) (d : ℕ) :
    Fintype.card (WeightedCube.Carrier.Rows (labels e) d ⊕ ↥(labels e)) =
      b + (d+1)^b := by
  rw [Fintype.card_sum,WeightedCube.Table.Positions.box_size,
    Fintype.card_coe,card_labels,add_comm]

end WScaling.Change.Search

end

/-
Search is specified in terms of the old evaluation oracle, with no
access to an optimizer or to a later state. Its window hypothesis is
fulfilled by the literal padded polynomial. Any lift differing by the
last noise scale also works.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface

variable {K k Γ α ι I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype I] [DecidableEq k] [DecidableEq I] [Algebra k K]
    {n a d : ℕ} {f : I → WSlope.Test (Local a d) k}
    {b : Stored n a d (Rows f) k}
    {P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι} {T : K}
    {l : Series P.r T}

def Outcome (f : I → WSlope.Test (Local a d) k) (b : Stored n a d (Rows f) k)
    (z : Setting n k) : Prop :=
  Light d z.freeze ∧ ∀ F p s, Explains f b F p s →
    BalancedPins (Time.model k) F p s d a z.freeze z.origin

structure Window (f : I → WSlope.Test (Local a d) k) (b : Stored n a d (Rows f) k)
    {P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι} {T : K} (l : Series P.r T) where
  degree : P.n = d
  scale : T ^ b.prec = P.s
  base : algebraMap k K = l.base
  constants : P.ConstantData k
  layers : Family n b.prec k
  evaluates : Evaluates layers (recall b).sample
  near : Weighted.Gauss.norm P.u
    (WeightedCube.Carrier.combination (WeightedCube.Carrier.Spectrum.powers T b.prec)
      (pad layers) - P.p) ≤ P.u P.s

variable {F : Poly n k} {p : Weight n} {s : State n k}
    (W : Window f b l) [Infinite k]

theorem layers_determined {q : Family n b.prec k} (hq : Evaluates q (recall b).sample)
    (h : Explains f b F p s) : q = current F p s.mu b.prec := by
  have he := (recall_fits h.1 h.2.2.1.stored h.2.2.1.usable.2).2.2
  funext j
  apply MvPolynomial.funext
  intro x
  exact (hq x j).symm.trans (he x j)

include W in
theorem Window.close (h : Explains f b F p s) :
    Weighted.Gauss.norm P.u (P.p-profile T p s.mu (MvPolynomial.map l.base F)) ≤ P.u P.s := by
  let v := (Gauge.ofVal P.u).poly (Fin n)
  let q := WeightedCube.Carrier.combination (WeightedCube.Carrier.Spectrum.powers T b.prec)
    (pad W.layers)
  let H := profile T p s.mu (MvPolynomial.map l.base F)
  have hq : v (q-H) ≤ P.u P.s := by
    rw [← W.scale]
    unfold q
    rw [layers_determined W.evaluates h]
    exact combination_close l W.base h.2.1 _
  have hp : v (P.p-q) ≤ P.u P.s := by
    rw [← neg_sub,v.neg]
    exact W.near
  change v (P.p-H) ≤ _
  rw [← sub_add_sub_cancel P.p q H]
  exact (v.add _ _).trans (max_le hp hq)

end WScaling.Change.Search

end

/-
One family of consecutive odd half-steps for all requested block sizes.
The count is H! times the input precision. There is no dependence on
the numerical size of a signed objective coefficient.
-/

noncomputable section
namespace WScaling.Change.Search
open Weighted.Gauss

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n H N : ℕ}

def mid (T : K) (count q : ℕ) := T ^ (2 * min (q-1) (count-1) + 1)

def edge (T : K) (q : ℕ) := T ^ (2*q)

theorem mid_value (u : Valuation K Γ) (T : K) {count q : ℕ} (hq : q < count) :
    u (mid T count (q+1)) = u T ^ (2*(q:ℤ)+1) := by
  rw [mid,Nat.add_sub_cancel,min_eq_left (show q ≤ count-1 by omega),map_pow]
  rw [← zpow_natCast]
  simp

theorem edge_value (u : Valuation K Γ) (T : K) (q : ℕ) :
    u (edge T q) = u T ^ (2*(q:ℤ)) := by
  rw [edge,map_pow,← zpow_natCast]
  simp

theorem mid_bound (l : Series r T) {count : ℕ} (hc : 0 < count) (q : ℕ) :
    u (edge T count) ≤ u (mid T count q) := by
  rw [edge,mid,map_pow,map_pow,pow_le_pow_iff_right_of_lt_one₀ (u.pos_iff.mpr l.nz) l.small]
  omega

theorem edge_end (T : K) (H N : ℕ) :
    edge T (H.factorial*N) = (T^(2*H.factorial)) ^ N := by
  rw [edge,← mul_assoc,pow_mul]

variable {α ι : Type} [Fintype α] [Fintype ι]
    {P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι}
    (l : Series P.r T)
    (ht : (T^(2*H.factorial)) ^ N = P.s) (hp : 0 < N)

def assignment (idx : Finset (Fin n) → α) (degree : ℕ → ℕ) (limit : ℕ)
    (covers : ∀ A : Finset (Fin n), A.card ≤ limit → (P.a (idx A)).A = A)
    (l : Series P.r T) (ht : (T^(2*H.factorial)) ^ N = P.s) (hp : 0 < N) :
    P.Assignment where
  idx := idx
  scale := mid T (H.factorial*N)
  degree := degree
  scaleBound q := by
    rw [← ht,← edge_end]
    exact mid_bound l (Nat.mul_pos (Nat.factorial_pos H) hp) q
  limit := limit
  covers := covers

def partition (U : P.Assignment) (l : Series P.r T)
    (ht : (T^(2*H.factorial)) ^ N = P.s) (hp : 0 < N)
    (hm : U.scale = mid T (H.factorial*N))
    (hH : ∀ m ≤ U.limit, U.testBound m ≤ H)
    (hG : Over (l.ramified H).emb.fieldRange P.p)
    (hc : ∀ c, P.allowed c → ∀ i, ∃ z, l.base z = c i) : U.Partition where
  E := (l.ramified H).emb.fieldRange
  powers := hG
  centers c h i := by
    obtain ⟨z,hz⟩ := hc _ h i
    rw [← hz]
    exact (l.ramified H).mem_base z
  H := H
  cap := hH
  ρ := P.u T
  discrete := l.mesh_discrete H
  pos := P.u.pos_iff.mpr l.nz
  small := l.small
  count := H.factorial*N
  nonempty := Nat.mul_pos (Nat.factorial_pos H) hp
  edge := edge T
  step q _ := edge_value _ _ q
  middle q hq := by rw [hm]; exact mid_value _ _ hq
  final := (edge_end _ _ _).trans ht

end WScaling.Change.Search

end

/-
The precise remaining inputs from the ordered-row theorem. All completed
runs, including runs making arbitrary legal tie choices, obey the
explicit bounds and give a correct old setting.
-/

noncomputable section
namespace WScaling.Change.Search
open WSlope.Global WScaling.Interface
open WeightedCube.Carrier.Plan

variable {K k Γ α ι β I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype β] [Fintype I] [DecidableEq k] [DecidableEq I]
    [Algebra k K] {n a d : ℕ} {f : I → WSlope.Test (Local a d) k}
    {b : Stored n a d (Rows f) k}
    {P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι} {T : K}
    {l : Series P.r T} {U : P.Assignment} {L : P.ListOfTests β}
    {x y : WeightedCube.Carrier.State (Fin n) K α}

structure Guide (f : I → WSlope.Test (Local a d) k) (b : Stored n a d (Rows f) k)
    {P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι} {T : K} (l : Series P.r T)
    (L : P.ListOfTests β) (U : P.Assignment) (x : WeightedCube.Carrier.State (Fin n) K α)
    extends Window f b l where
  start : P.Legal x
  D : ℕ
  S : ℕ
  cap : ℕ → ℕ
  j : ℕ → ℕ
  mono : Monotone j
  large : (Weighted.Falling.Rows.model D S j cap mono).cutoff ≤ P.width
  deep : j (Weighted.Falling.Rows.model D S j cap mono).depth ≤ U.limit
  cover : a+1 ≤ j 0
  grow : ∀ i, j i + j i < j (i+1)
  degrees : ∀ A : Finset (Fin n), A.card ≤ j 0 →
    Weighted.Chart.testDegree (Fintype.card (WeightedCube.Carrier.Rows A P.n ⊕ A)) P.n ≤
      U.degree A.card
  mesh : U.LastInterval (j 0)
  prepare : ∀ z y, ComparisonPoints L z y →
    ∃ w : Weighted.Falling.Rows.Data D S (Fin n) cap, w.P = mesh.count ∧
      (U.problem y).Checks (Weighted.Falling.Rows.sample mono w)

end WScaling.Change.Search

end

/-
Finite lists for numerical search. The only predicates used in the
search loop will be comparisons of finitely many scores and request
values. No test of universal equality or readiness occurs in this loop.
-/

noncomputable section
namespace WScaling.Change.Search
open scoped Classical

variable {A : Type} [Fintype A] {n w : ℕ}

abbrev Slots (n w : ℕ) := Σ j : Fin (w+1), (Fin j.val → Fin n)

def cuts (s : Slots n w) := Finset.univ.image s.2

theorem cuts_le (s : Slots n w) : (cuts s).card ≤ w :=
  Finset.card_image_le.trans (by simpa using Nat.le_of_lt_succ s.1.isLt)

theorem slots_count (n w : ℕ) :
    Fintype.card (Slots n w) = ∑ i : Fin (w+1), n ^ i.val := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin]

end WScaling.Change.Search

end

/-
Cardinalities of the finite candidate lists.  They are polynomial in the
ambient size, grid size, number of observers and number of requests when
the maximum observer size and the search width are fixed.
-/

noncomputable section
namespace WScaling.Change.Search
open WSlope.Global WSlope.Param

variable {K k Γ α ι β : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [Fintype β] {n : ℕ} (P : WeightedCube.Carrier.Plan (Fin n) K Γ k α ι)
    (x : WeightedCube.Carrier.State (Fin n) K α)

theorem sum_bound {A : Type} [Fintype A] {f : A → ℕ} {N : ℕ}
    (h : ∀ i, f i ≤ N) : ∑ i, f i ≤ Fintype.card A * N := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f N (fun i _ => h i)

theorem slots_bound (n w : ℕ) : Fintype.card (Slots n w) ≤ (w+1)*(n+1)^w := by
  rw [slots_count]
  apply le_trans _ (le_of_eq (congrArg (fun i => i*(n+1)^w) (Fintype.card_fin (w+1))))
  apply sum_bound
  intro i
  exact (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ i.isLt))

theorem price_count {r : ℕ} (hr : ∀ i, P.productLength i ≤ r) (N : ℕ) :
    P.scoreBound N ≤ Fintype.card α * (N*r+1) :=
  sum_bound (fun i => Nat.add_le_add_right (Nat.mul_le_mul_left _ (hr i)) _)

end WScaling.Change.Search

end

/-
A concrete search plan. Enumerate all bounded ordered tuples and use
their images as observer sets. Different orders of one set are harmless.
Take the monomial basis for each observer, start at the guarded point, and keep the
numerical points in the constant field at every grid move.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n limit N d : ℕ}

def locate (limit : ℕ) (A : Finset (Fin n)) : Slots n limit :=
  if h : A.card ≤ limit then
    ⟨⟨A.card,Nat.lt_succ_of_le h⟩,fun i => (A.equivFin.symm i).val⟩
  else
    ⟨0,Fin.elim0⟩

theorem locate_eq {A : Finset (Fin n)} (h : A.card ≤ limit) :
    cuts (locate limit A) = A := by
  rw [locate,dif_pos h]
  ext i
  rw [cuts,Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (A.equivFin.symm j).property
  · intro hi
    refine ⟨A.equivFin ⟨i,hi⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨i,hi⟩)

def basis (K : Type) [Field K] (d : ℕ) (B : ℕ → ℕ) (j : Slots n limit) :=
  WeightedCube.Carrier.standardObserver K d (cuts j) (B (cuts j).card)

structure Layout (n d : ℕ) (K k : Type) [Field K] [Field k] where
  positive : 1 ≤ d
  limit : ℕ
  width : ℕ
  B : ℕ → ℕ
  grid : Finset k
  guards : Guard n k
  large : ∀ j : Slots n limit, (basis K d B j).large
  small : ∀ j : Slots n limit, (basis K d B j).count ≤ width
  enough : ∀ j : Slots n limit,
    WeightedCube.Carrier.cost (basis (n := n) (limit := limit) K d B) +
      (basis K d B j).cost + (∑ i, guards.cost i) < grid.card

theorem closed_constant (l : Series r T) (b : Fin n → K) (h : ∀ i, ∃ z, l.base z = b i)
    (D : Finset (Fin n)) (w : D → k) (i : Fin n) :
    ∃ z, l.base z = WeightedCube.Carrier.after u D b (l.constants ∘ w) i := by
  obtain ⟨z,hz⟩ := h i
  by_cases hi : i ∈ D
  · refine ⟨z + w ⟨i,hi⟩,?_⟩
    rw [map_add,hz,WeightedCube.Carrier.after,WeightedCube.Carrier.moved,
      WeightedCube.Carrier.extend,dif_pos hi]
    rfl
  · exact ⟨z,by simp [WeightedCube.Carrier.after,WeightedCube.Carrier.moved,
      WeightedCube.Carrier.extend,hi,hz]⟩

variable [Algebra k K]

def truncated (T : K) (q : Family n N k) :=
  WeightedCube.Carrier.combination (WeightedCube.Carrier.Spectrum.powers T N) (pad q)

theorem truncated_degree (T : K) {q : Family n N k} (hq : PerDegree d q) :
    WeightedCube.Table.Bounded d (truncated T q) := by
  intro i
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j _
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degree_map_le _ _ _).trans
  unfold pad
  split
  · exact hq _ _
  · simp

def Layout.plan (R : Layout n d K k) (l : Series r T) (q : Family n N k)
    (hq : PerDegree d q) :
    WeightedCube.Carrier.Plan (Fin n) K Γ k (Slots n R.limit) R.guards.I where
  n := d
  hn := R.positive
  p := truncated T q
  hp := truncated_degree T hq
  s := T ^ N
  hs := pow_ne_zero _ l.nz
  a := basis K d R.B
  large := R.large
  u := u
  r := r
  grid := R.grid
  lift := l.constants
  hl := l.lift
  width := R.width
  common := R.guards.requests l
  grid₁ j := by rw [Guard.fees]; exact R.enough j
  allowed b := ∀ i, ∃ z, l.base z = b i
  closed b h D w _ := closed_constant l b h D w

def Layout.initial (R : Layout n d K k) (l : Series r T) :
    WeightedCube.Carrier.State (Fin n) K (Slots n R.limit) :=
  ⟨l.base ∘ R.guards.start,fun _ => ∅⟩

variable (R : Layout n d K k) (l : Series r T) (q : Family n N k) (hq : PerDegree d q)

theorem Layout.legal : (R.plan l q hq).Legal (R.initial l) :=
  ⟨fun _ => ⟨_,rfl⟩,fun _ => Nat.zero_le _,R.guards.initial l⟩

theorem Layout.legal_point {y : WeightedCube.Carrier.State (Fin n) K (Slots n R.limit)}
    (hy : (R.plan l q hq).Legal y) :
    ∃ θ : Fin n → k, l.base ∘ θ = y.center ∧ ∀ i, eval θ (R.guards.f i) ≠ 0 := by
  have hc : ∀ i, ∃ z, l.base z = y.center i := hy.allowed
  choose θ hθ using hc
  have he : l.base ∘ θ = y.center := funext hθ
  exact ⟨θ,he,(R.guards.satisfied_iff l θ).mp (by rw [he]; exact hy.good)⟩

theorem Layout.constant (ha : algebraMap k K = l.base) : (R.plan l q hq).ConstantData k := by
  refine ⟨?_,?_,fun _ => WeightedCube.Carrier.standard_monomials _ _ _⟩
  · intro x hx
    rw [ha]
    exact l.base_unit hx
  · intro b hb i
    rw [ha]
    exact hb i

end WScaling.Change.Search

end

/-
Construct the carrier window and partition from a grid layout, the
coefficients represented by the stored evaluator and the bound on
observer products. The old profile is never an input to these definitions.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface
open scoped Classical

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n N d H a : ℕ}
    [Algebra k K] (R : Layout n d K k) (l : Series r T)
    (q : Family n N k) (hq : PerDegree d q)

def Layout.height (R : Layout n d K k) :=
  (Finset.range (R.limit+1)).sup (fun m =>
    (((d+1)^m + m) + R.B m).choose (R.B m) * R.B m)

omit [Algebra k K] in
theorem Layout.cap (m : ℕ) (hm : m ≤ R.limit) :
    (((d+1)^m + m) + R.B m).choose (R.B m) * R.B m ≤ R.height :=
  Finset.le_sup (f := fun i => (((d+1)^i + i) + R.B i).choose (R.B i) * R.B i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

def Layout.assign (hp : 0 < N) :
    (R.plan (l.ramified R.height) q hq).Assignment :=
  assignment (P := R.plan (l.ramified R.height) q hq) (H := R.height)
    (locate R.limit) R.B R.limit (fun _ h => locate_eq h) l rfl hp

theorem Layout.assign_degrees (hp : 0 < N) (A : Finset (Fin n)) (h : A.card ≤ R.limit) :
    Weighted.Chart.testDegree (Fintype.card (WeightedCube.Carrier.Rows A d ⊕ A)) d ≤
      (R.assign l q hq hp).degree A.card := by
  have hb := R.large (locate R.limit A)
  change Weighted.Chart.testDegree
    (Fintype.card (WeightedCube.Carrier.Rows (cuts (locate R.limit A)) d ⊕
      ↥(cuts (locate R.limit A)))) d ≤ R.B (cuts (locate R.limit A)).card at hb
  simpa only [locate_eq h] using hb

def Layout.mesh (ha : algebraMap k K = l.base) (hp : 0 < N) :
    (R.assign l q hq hp).Partition :=
  partition (R.assign l q hq hp) l (H := R.height) rfl hp rfl R.cap
    ((l.ramified R.height).over_pad ha q) (fun _ hc => hc)

variable [Fintype I] [DecidableEq I] [DecidableEq k]
    {f : I → WSlope.Test (Local a d) k} {b : Stored n a d (Rows f) k}

def Layout.window (ha : algebraMap k K = l.base)
    (q : Family n b.prec k) (hq : PerDegree d q) (he : Evaluates q (recall b).sample) :
    Window f b (P := R.plan l q hq) l where
  degree := rfl
  scale := rfl
  base := ha
  constants := R.constant l q hq ha
  layers := q
  evaluates := he
  near := by
    change Weighted.Gauss.norm u (truncated T q - truncated T q) ≤ _
    rw [sub_self]
    exact ((Gauge.ofVal u).poly (Fin n)).zero.le.trans zero_le'

end WScaling.Change.Search

end

/-
An observation on a bounded carrier can be read by two bounded pieces
of interpolation. Displacements in the observer variables are applied
after the carrier displacement, including on their intersection.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial WScaling.Interface
open WeightedCube.Carrier
open scoped Classical

variable {k : Type} [Field k] {n d : ℕ}
    (A R : Finset (Fin n)) (c : Fin n → k)

def vary (A : Finset (Fin n)) (c x : Fin n → k) (i : Fin n) :=
  c i + if i ∈ A then x i else 0

theorem vary_point (x : Fin n → k) :
    eval x ∘ WeightedCube.Table.point (active A) c = vary A c x := by
  funext i
  by_cases h : i ∈ A <;> simp [vary,active_point,h]

theorem vary_eval (x : Fin n → k) (p : Poly n k) :
    eval x (WeightedCube.Table.localize (active A) c p) = eval (vary A c x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [WeightedCube.Table.localize,eval₂Hom_C,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,WeightedCube.Table.localize,eval₂Hom_X',eval_X]
    exact congrArg _ (congrFun (vary_point A c x) i)

def digits (a : WeightedCube.Carrier.Rows A d) (i : Fin n) : Fin (d+1) :=
  if h : i ∈ A then a ⟨i,h⟩ else 0

theorem digits_val (a : WeightedCube.Carrier.Rows A d) (i : Fin n) :
    (digits A a i).val = exponent A d a i := by
  by_cases hi : i ∈ A
  · rw [digits,dif_pos hi]
    exact (Finsupp.mapDomain_apply Subtype.val_injective ((WeightedCube.Table.Positions.box A d).e a)
      (⟨i,hi⟩ : A)).symm
  · rw [digits,dif_neg hi,exponent_support A d a i hi]
    rfl

end WScaling.Change.Search

end

/-
The guard family indexes all observer sets and all interior samples of
a single common mesh. No inference from the final precision to earlier
ones is made. Count and degree estimates are stated over the same
residue field as the sampling grid.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope WSlope.Global
open WeightedCube.Carrier
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n s d limit count : ℕ}

abbrev Sensors (n limit count : ℕ) :=
  {A : Finset (Fin n) // A.card ≤ limit} × Fin count

structure Shield (l : Series r T) (c : Fin n → k) (p : Poly n K)
    (d s limit count : ℕ) (a : ℕ → K) (B : ℕ → ℕ) where
  positive : 1 ≤ d
  hp : WeightedCube.Table.Bounded d p
  I : Sensors n limit count → Type
  finite : ∀ i, Finite (I i)
  Q : ∀ i, High.GlobalTests s (I i) r i.1.val (l.base ∘ c) p d (a i.2.val) (B i.1.val.card)
  good : ∀ i, (Q i).GoodCenter
  interior : ∀ i, (Q i).Interior

end WScaling.Change.Search

end
