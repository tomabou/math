import WeightedEdmonds.Cube.Rows
import WeightedEdmonds.Local.Initialization
import WeightedEdmonds.Scaling.Series

/-
The residue of a specialized normalized polynomial is the value of the
literal first layer over k. This isomorphism of observations uses
constants of order zero, with no choice of lifts depending on the point.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss

variable {K k Γ U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k}

def Series.integralEval (l : Series r T) : _root_.Polynomial k →+* u.integer :=
  Polynomial.eval₂RingHom l.constants ⟨T,l.small.le⟩

theorem Series.integralEval_C (l : Series r T) (a : k) :
    l.integralEval (Polynomial.C a) = l.constants a := Polynomial.eval₂_C _ _

theorem Series.integralEval_X (l : Series r T) :
    l.integralEval Polynomial.X = ⟨T,l.small.le⟩ := Polynomial.eval₂_X _ _

theorem Series.integralEval_lift (l : Series r T) :
    u.integer.subtype.comp l.integralEval = l.eval := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,l.integralEval_C,l.eval_C]
    rfl
  · rw [RingHom.comp_apply,l.integralEval_X,l.eval_X]
    rfl

theorem Series.integralEval_red (l : Series r T) :
    r.red.comp l.integralEval = Polynomial.constantCoeff := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,l.integralEval_C,l.lift]
    simp
  · rw [RingHom.comp_apply,l.integralEval_X,l.red_T]
    simp

theorem Series.profile_value (l : Series r T) (hs : Valid (terms F) p s) (θ : Fin n → k) :
    u (MvPolynomial.eval (l.base ∘ θ) (profile T p s.mu (MvPolynomial.map l.base F))) = 1 ↔
    MvPolynomial.eval θ (WScaling.Polynomial.normalized p s.mu F 0) ≠ 0 := by
  let G := WSlope.Param.lifted F p s.mu
  let H := MvPolynomial.map l.integralEval G
  have hl : MvPolynomial.map u.integer.subtype H = profile T p s.mu (MvPolynomial.map l.base F) := by
    unfold H
    rw [← l.profile_lift hs,map_map,l.integralEval_lift]
  have hr : MvPolynomial.map r.red H = WScaling.Polynomial.normalized p s.mu F 0 := by
    have he : MvPolynomial.map r.red H = WSlope.Param.layer G 0 := by
      unfold H
      rw [map_map,l.integralEval_red]
      apply MvPolynomial.ext
      intro a
      rw [coeff_map,WSlope.Param.layer_coeff]
      rfl
    rw [he]
    exact congrFun (WSlope.Param.lifted_layers hs 1) (0 : Fin 1)
  have hx : l.base ∘ θ = u.integer.subtype ∘ (l.constants ∘ θ) := rfl
  have hy : r.red ∘ (l.constants ∘ θ) = θ := funext (fun _ => l.lift _)
  rw [← hl,hx,eval_lift,← hr]
  have hv := eval_lift r.red (l.constants ∘ θ) H
  rw [hy] at hv
  rw [hv]
  exact (r.unit _).symm

theorem Series.specialize_eval (l : Series r T) (c : U → k)
    (δ : Fin n → MvPolynomial U k) (G : Poly n K) :
    l.specialize c (eval₂Hom C (l.liftChart δ) G) = MvPolynomial.eval (l.base ∘ point δ c) G := by
  rw [← l.specialize_liftChart]
  exact atPoint_eval u (l.constants ∘ c) _ _

end WScaling.Change

end

/-
The mesh may use a ramified field.  Only the original rational function
field k(t) is needed by the scaling invariant.  Every chosen Series
extends uniquely from its coefficient section and its time parameter to
an embedding of k(t), which preserves comparisons of Gauss norms.
-/

noncomputable section
namespace WScaling.Change
open Weighted.Gauss
open _root_.Polynomial

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K}

theorem Series.eval_order (l : Series r T) {p : _root_.Polynomial k} (hp : p ≠ 0) :
    u (l.eval p) = u T ^ p.natTrailingDegree := by
  let d := p.natTrailingDegree
  have hdiv : X ^ d ∣ p := X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  obtain ⟨g,hg⟩ := hdiv
  have hc : g.coeff 0 ≠ 0 := by
    have hn : p.coeff d ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hp
    rwa [hg,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self] at hn
  have hu : u (l.eval g) = 1 := by
    rw [← l.integralEval_lift,RingHom.comp_apply]
    apply (r.unit _).mp
    rw [← RingHom.comp_apply,l.integralEval_red,constantCoeff_apply]
    exact hc
  conv_lhs => rw [hg,map_mul,map_pow,l.eval_X,Valuation.map_mul,hu,mul_one,map_pow]

theorem Series.eval_ne (l : Series r T) {p : _root_.Polynomial k} (hp : p ≠ 0) :
    l.eval p ≠ 0 := by
  apply u.pos_iff.mp
  rw [l.eval_order hp]
  exact pow_pos (u.pos_iff.mpr l.nz) _

theorem Series.eval_injective (l : Series r T) : Function.Injective l.eval := by
  intro p q he
  by_contra hn
  exact l.eval_ne (sub_ne_zero.mpr hn) (by rw [map_sub,he,sub_self])

def Series.emb (l : Series r T) : Time.Q k →+* K :=
  IsFractionRing.lift l.eval_injective

theorem Series.emb_poly (l : Series r T) (p : _root_.Polynomial k) :
    l.emb (Time.embed p) = l.eval p :=
  IsFractionRing.lift_algebraMap l.eval_injective p

theorem Series.emb_base (l : Series r T) :
    l.emb.comp (Time.model k).base = l.base := by
  apply RingHom.ext
  intro a
  change l.emb (Time.embed (C a)) = l.base a
  rw [l.emb_poly,l.eval_C]

theorem Series.emb_time (l : Series r T) : l.emb (Time.t k) = T := by
  rw [Time.t,l.emb_poly,l.eval_X]

theorem Series.order_compare (l : Series r T) (p q : _root_.Polynomial k) :
    u (l.eval p) ≤ u (l.eval q) ↔ Time.weight p ≤ Time.weight q := by
  by_cases hp : p = 0
  · rw [hp,map_zero,map_zero,Time.weight_zero]
    exact iff_of_true zero_le' zero_le'
  by_cases hq : q = 0
  · rw [hq,map_zero,map_zero,Time.weight_zero]
    exact iff_of_false (not_le.mpr (u.pos_iff.mpr (l.eval_ne hp)))
      (not_le.mpr (Time.weight_pos hp))
  rw [l.eval_order hp,l.eval_order hq,pow_le_pow_iff_right_of_lt_one₀ (u.pos_iff.mpr l.nz) l.small,
    Time.weight_nonzero hp,Time.weight_nonzero hq,WithZero.exp_le_exp]
  omega

theorem Series.emb_compare (l : Series r T) (x y : Time.Q k) :
    u (l.emb x) ≤ u (l.emb y) ↔ Time.valuation k x ≤ Time.valuation k y := by
  obtain ⟨p,q,hq,rfl⟩ := Time.quotient x
  obtain ⟨g,h,hh,rfl⟩ := Time.quotient y
  simp only [map_div₀,l.emb_poly,Time.valuation_embed]
  rw [div_le_div_iff₀ (u.pos_iff.mpr (l.eval_ne hq)) (u.pos_iff.mpr (l.eval_ne hh)),
    div_le_div_iff₀ (Time.weight_pos hq) (Time.weight_pos hh),← Valuation.map_mul,
    ← Valuation.map_mul,← map_mul,← map_mul,← Time.weight_mul,← Time.weight_mul]
  exact l.order_compare _ _

end WScaling.Change

end

/-
An explicit family of old charts, one per old block of size at most
a+1. Each chart has independent polynomial parameters over k. The next
block and leading tests hold generically on their assigned old charts.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ U A : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d P : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {ε : ℤ} {θ : Fin n → k}
    {sys : System a d A k}

abbrev Tasks (a n : ℕ) := Option (Block a (Fin n))

def Series.Family (l : Series r T) (F : Poly n k) (p : Weight n) (s : State n k)
    (d a : ℕ) (δ : (b : ℕ) → Block b (Fin n) → Fin n → MvPolynomial U k) : Prop :=
  ∀ b ≤ a+1, ∀ e : Block b (Fin n), l.Prepared F p s d e (blockLabels e) (δ b e)

end WScaling.Change

end

/-
An actual old determinant score in the bounded test space, linked directly
to Series.Prepared. The basis can be replaced by any full basis via
Stage.score_selected. The chart parameters are coefficient-field
polynomials, so a numerical specialization is genuinely over k.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a b d : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {l : Series r T}
    {δ : (b : ℕ) → Block b (Fin n) → Fin n → Poly n k}

def Series.integralChart (l : Series r T) (z : Fin n → Poly n k) : Fin n → Poly n u.integer :=
  MvPolynomial.map l.constants ∘ z

theorem Series.integralChart_eq (l : Series r T) (z : Fin n → Poly n k) :
    inc u (Fin n) ∘ l.integralChart z = l.liftChart z := by
  funext i
  rw [Function.comp_apply,inc,Series.integralChart,Function.comp_apply,map_map]
  rfl

theorem Series.axes (l : Series r T) {z : Fin n → Poly n k} (hz : Axes z) :
    Axes (inc u (Fin n) ∘ l.integralChart z) := by
  rw [l.integralChart_eq]
  intro i
  exact ⟨(degree_map_le _ _ i).trans (hz i).1,fun j hj =>
    Nat.eq_zero_of_le_zero ((degree_map_le _ _ i).trans ((hz i).2 _ hj).le)⟩

def scoreCut (b d : ℕ) := Weighted.Chart.testDegree (Fintype.card (RawVars (box (Fin b) d))) d

def Series.Balanced (l : Series r T) (F : Poly n k) (p : Weight n) (s : State n k)
    (d : ℕ) (e : Block b (Fin n)) (z : Fin n → Poly n k) : Prop :=
  SameScore u T (MvPolynomial.map l.base F) p (l.raised p s F) d e (blockLabels e)
    (l.integralChart z) (Module.finBasis K
      (restrictTotalDegree (RawVars (box (Fin b) d)) K (scoreCut b d)))

theorem Series.balanced_iff (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (hp : (d : ℤ) < s.prec) (h1 : 1 ≤ d)
    (e : Block b (Fin n)) {z : Fin n → Poly n k} (hz : Axes z) :
    l.Balanced F p s d e z ↔ l.Prepared F p s d e (blockLabels e) z := by
  unfold Series.Balanced Series.Prepared
  rw [(l.raised_stage hs hd hp).score_selected r (blockLabels_spec e) _
    (l.axes hz) _ h1 (le_refl (scoreCut b d)),l.integralChart_eq]

end WScaling.Change

end

/-
Sparse old charts genuinely over the coefficient field. A common point is
allowed, while the free coordinate sets may differ arbitrarily from block
to block. This is a generic existence theorem. The global deterministic
improvement process is a separate result.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global
open scoped Classical

variable {K k Γ U I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a b d : ℕ}

def pin (v : Set U) (θ : U → k) (j : U) : MvPolynomial U k :=
  if j ∈ v then C (θ j) else X j

theorem axes_pin (v : Set U) (θ : U → k) : Axes (pin v θ) := by
  intro i
  constructor
  · unfold pin
    split <;> simp [degreeOf_X]
  · intro j hj
    unfold pin
    split <;> simp [degreeOf_X,Ne.symm hj]

end WScaling.Change

end

/-
A simultaneous family of old charts can use a single frozen point θ and
at most b+(d+1)^b free coordinates for each block of arity b. The
indicator of each free-coordinate set is independent of θ on this open
set. This assertion is independent of the old center-search procedure.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a b d : ℕ}
    {F : Poly n k} {p : Weight n} {s : State n k}

def Light (d : ℕ) (w : (b : ℕ) → Block b (Fin n) → Set (Fin n)) : Prop :=
  ∀ b (e : Block b (Fin n)), Fintype.card (↥(w b e)ᶜ) ≤ b + (d+1)^b

def pins (w : (b : ℕ) → Block b (Fin n) → Set (Fin n)) (x : Fin n → k)
    (b : ℕ) (e : Block b (Fin n)) := pin (w b e) x

end WScaling.Change

end

/-
From the assigned old charts to the output of the actual digit command.
The stored input is accessed only via its WSlope evaluator. The digit
routine discovers the lost precision by a single-point probe, constructs
the new shifted coefficients by interpolation, and publishes a ready
WSlope state. The full-support state s is a proof parameter only.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ U A : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {ε : ℤ} {θ : Fin n → k}
    {sys : System a d A k} {l : Series r T}
    {δ : (b : ℕ) → Block b (Fin n) → Fin n → MvPolynomial U k}
    [Fintype A] [DecidableEq A] [DecidableEq k]

def Usable (F : Poly n k) (p : Weight n) (s : State n k)
    (b : WScaling.Interface.Stored n a d A k) : Prop :=
  WScaling.Interface.Matches F p s b ∧ WScaling.Interface.Prepared F p s b

end WScaling.Change

end

/-
An ordered WSlope block and an unordered search observer carry the same
displacement coefficients.  Identify their rows by extension by zero.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WSlope.Global WeightedCube.Carrier WeightedCube.Table
open scoped Classical

variable {K R : Type} [CommRing K] [CommRing R] {n b d : ℕ}

def labels (e : Block b (Fin n)) : Finset (Fin n) := Finset.univ.map e

theorem card_labels (e : Block b (Fin n)) : (labels e).card = b := by
  simp [labels]

theorem in_labels (e : Block b (Fin n)) (m : Fin n) :
    m ∈ labels e ↔ m ∈ Set.range e := by
  simp [labels,Set.mem_range]

def embed (e : Block b (Fin n)) (i : Fin b) : ↥(labels e) :=
  ⟨e i,(in_labels e _).mpr ⟨i,rfl⟩⟩

def row (e : Block b (Fin n)) (a : ↥(box (Fin b) d)) : Rows (labels e) d :=
  fun j => ⟨(a.val.mapDomain e) j.val,by
    obtain ⟨i,hi⟩ := (in_labels e _).mp j.property
    rw [← hi,Finsupp.mapDomain_apply e.injective]
    exact Nat.lt_succ_of_le ((mem_box d _).mp a.property i)⟩

theorem exponent_row (e : Block b (Fin n)) (a : ↥(box (Fin b) d)) :
    exponent (labels e) d (row e a) = a.val.mapDomain e := by
  ext j
  by_cases h : j ∈ labels e
  · let y : ↥(labels e) := ⟨j,h⟩
    exact Finsupp.mapDomain_apply Subtype.val_injective _ y
  · rw [exponent_support _ _ _ _ h]
    exact (Finsupp.mapDomain_notin_range a.val j (mt (in_labels e j).mpr h)).symm

def index (e : Block b (Fin n)) (d : ℕ) :
    RawVars (box (Fin b) d) → Rows (labels e) d ⊕ ↥(labels e) :=
  Sum.elim (Sum.inr ∘ embed e) (Sum.inl ∘ row e)

theorem rename_mask (e : Block b (Fin n)) (m : Fin n) :
    rename e (mask (blockLabels e) m : MvPolynomial (Fin b) R) =
      if m ∈ labels e then X m else 0 := by
  by_cases h : m ∈ labels e
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := (in_labels e m).mp h
    rw [mask,(blockLabels_spec e).left]
    exact rename_X _ _
  · rw [if_neg h,mask,blockLabels,dif_neg (mt (in_labels e m).mpr h)]
    exact map_zero _

theorem chart_localize (e : Block b (Fin n)) (φ : K →+* R) (x : Fin n → R)
    (G : MvPolynomial (Fin n) K) :
    rename e (chart φ x (blockLabels e) G) =
      localize (active (labels e)) x (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [chart_C,rename_C,map_C,localize,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,chart_X,map_add,rename_C,rename_mask,
      map_X,localize,eval₂Hom_X',active_point]

theorem data_index (e : Block b (Fin n)) (d : ℕ) (φ : K →+* R) (x : Fin n → R)
    (G : MvPolynomial (Fin n) K) :
    data (labels e) d x (MvPolynomial.map φ G) ∘ index e d =
      chartData (box (Fin b) d) e (blockLabels e) φ x G := by
  funext z
  cases z with
  | inl i => rfl
  | inr a =>
    change coeff (exponent _ d (row e a)) (localize (active (labels e)) x (MvPolynomial.map φ G)) =
      coeff a.val (chart φ x (blockLabels e) G)
    rw [← chart_localize e φ x G,exponent_row,coeff_rename_mapDomain e e.injective]

end WScaling.Change.Search

end

/-
A degree-bounded open condition through a specified numerical witness.
Keeping this point in the statement allows restriction to arbitrary
affine lines and coordinate subspaces, including zero-dimensional ones.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WSlope.Param

variable {k σ A : Type} [Field k] {n m a b : ℕ} {x : Fin n → k}
    {P R : (Fin n → k) → Prop}

def Touch (P : (Fin n → k) → Prop) (a : ℕ) (x : Fin n → k) : Prop :=
  ∃ f : Poly n k, MvPolynomial.eval x f ≠ 0 ∧ f.totalDegree ≤ a ∧
    ∀ y, MvPolynomial.eval y f ≠ 0 → P y

theorem touch_all [Fintype A] {p : A → (Fin n → k) → Prop}
    (h : ∀ i, Touch (p i) a x) :
    Touch (fun y => ∀ i, p i y) (Fintype.card A * a) x := by
  classical
  unfold Touch at h
  choose f hf hd ho using h
  refine ⟨∏ i, f i,?_,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  · apply (totalDegree_finset_prod _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => (f i).totalDegree)
      (g := fun _ => a) (fun i _ => hd i)
  · intro y hy i
    rw [map_prod] at hy
    exact ho i y (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i))

theorem Touch.restrict (δ : Fin n → Poly m k) (hc : ∀ i, (δ i).totalDegree ≤ 1)
    (c : Fin m → k) (h : Touch P a (point δ c)) :
    Budget (fun z => P (point δ z)) a := by
  obtain ⟨f,hf,hd,ho⟩ := h
  have he (z : Fin m → k) : MvPolynomial.eval z (eval₂Hom C δ f) =
      MvPolynomial.eval (point δ z) f := eval_substitution _ _ _
  refine ⟨eval₂Hom C δ f,?_,(affine_degree _ _ hc).trans hd,fun z hz => ho _ ?_⟩
  · intro hz
    exact hf (by rw [← he,hz,map_zero])
  · rw [← he]; exact hz

theorem budget_hit (P : (Fin n → k) → Prop) (h : Budget P a)
    (grid : Finset k) (hg : a < grid.card) :
    ∃ z : Fin n → k, (∀ i, z i ∈ grid) ∧ P z := by
  obtain ⟨f,hf,hd,ho⟩ := h
  obtain ⟨z,hz,hq⟩ := hit f hf grid (hd.trans_lt hg)
  exact ⟨z,hz,ho z hq⟩

end WScaling.Change

end

/-
Bounded-rank determinant application. Equality of one old score for
each block up to arity a+1 yields new WSlope oracle correctness without
assuming an output center, an output order or any output rank witness.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n N a d ℓ : ℕ} {p : Weight n}
    {s : State n k} {ε : ℤ}
    {f : WSlope.Param.Index ℓ (Local a d) → WSlope.Test (Local a d) k}

def BalancedPins (l : Series r T) (F : Poly n k) (p : Weight n) (s : State n k)
    (d a : ℕ) (w : (b : ℕ) → Block b (Fin n) → Set (Fin n)) (x : Fin n → k) : Prop :=
  ∀ b ≤ a+1, ∀ e : Block b (Fin n), l.Balanced F p s d e (pins w x b e)

end WScaling.Change

end

/-
One size bound handles a task for any block or the leading-value task.
A grid with more points than this bound suffices on a single pin chart.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WSlope.Param

variable {k A : Type} [Field k] {n a d P : ℕ}
    {F : Poly n k} {p : Weight n} {s : State n k}
    {sys : System a d A k} {x : Fin n → k}

theorem total_bound (hd : ∀ i, degreeOf i F ≤ d) : F.totalDegree ≤ n*d := by
  apply Finset.sup_le
  intro e he
  rw [Finsupp.sum_fintype _ _ (by simp)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (f := fun i => e i) (g := fun _ => d)
    (fun i _ => (monomial_le_degreeOf i he).trans (hd i))
  simpa using hh

variable [Fintype A]

def taskCost (sys : System a d A k) (n : ℕ) : ℕ :=
  max (n*d) (blockCost n sys.tests)

theorem pin_degree (w : Set (Fin n)) (x : Fin n → k) (i : Fin n) :
    (pin w x i).totalDegree ≤ 1 := by
  unfold pin
  split <;> simp

end WScaling.Change

end

/-
Compatibility of padded free-coordinate charts with carrier observations.
Translations of the entire ambient center preserve every noisy norm,
including at the endpoint of the precision interval.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WSlope.Global WeightedCube.Carrier
open scoped Classical

variable {K k R S Γ I J : Type} [Field K] [Field k] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ] {n b d : ℕ}

theorem Matches.project {v : Gauge R Γ} {w : Gauge S Γ}
    {φ : K →+* R} {ψ : K →+* S} {y : I → R} {z : I → S} {t : K}
    (h : Matches v φ y w ψ z t) (ι : J → I) :
    Matches v φ (y ∘ ι) w ψ (z ∘ ι) t :=
  h.push (fun j => X (ι j))
    (fun j => ⟨X (ι j),v.gauss_X _,noise_X _ _ _ _⟩)
    (fun j => ⟨X (ι j),w.gauss_X _,noise_X _ _ _ _⟩)

namespace Search

theorem shift_disc (v : Gauge K Γ) (e : Block b (Fin n)) (d : ℕ)
    (x : Fin n → MvPolynomial (Fin n) K) (z : Fin n → K) (hz : ∀ i, v (z i) ≤ 1)
    (G : MvPolynomial (Fin n) K) (t : K) (f : MvPolynomial (RawVars (box (Fin b) d)) K) :
    disc (v.poly (Fin n)) C
      (chartData (box (Fin b) d) e (blockLabels e) C (shift z ∘ x) G) t f =
    disc (v.poly (Fin n)) C
      (chartData (box (Fin b) d) e (blockLabels e) C x G) t f := by
  have he : (shift z).comp C = C := RingHom.ext (shift_C z)
  rw [disc,disc,← data_natural _ he,← noise_natural _ he]
  exact (v.poly (Fin n)).map_eq _ _ (v.shift_eq hz) _

def frozen (R : Finset (Fin n)) : Set (Fin n) := (R : Set (Fin n))ᶜ

variable {u : Valuation K Γ} {r : Weighted.Gauss.Data u k} {T : K}

theorem free_shift (l : Series r T) (R : Finset (Fin n)) (θ : Fin n → k) :
    WeightedCube.Table.point (active R) (l.base ∘ θ) =
      shift (l.base ∘ θ) ∘ l.liftChart (pin (frozen R) θ) := by
  funext i
  by_cases hi : i ∈ R
  · simp [active_point,hi,pin,frozen,Series.liftChart,shift_X,add_comm]
  · simp [active_point,hi,pin,frozen,Series.liftChart,shift_C]

theorem global_shift (z : Fin n → K) :
    WeightedCube.Table.point (active Finset.univ) z = shift z ∘ X := by
  funext i
  simp [active_point,shift_X,add_comm]

theorem unshift (l : Series r T) (e : Block b (Fin n)) (d : ℕ)
    (R : Finset (Fin n)) (θ : Fin n → k) (G : MvPolynomial (Fin n) K) (t : K)
    (h : Matches ((Gauge.ofVal u).poly (Fin n)) C
        (samples (labels e) R d (l.base ∘ θ) G) ((Gauge.ofVal u).poly (Fin n)) C
        (samples (labels e) Finset.univ d (l.base ∘ θ) G) t) :
    Matches ((Gauge.ofVal u).poly (Fin n)) C
        (chartData (box (Fin b) d) e (blockLabels e) C X G)
        ((Gauge.ofVal u).poly (Fin n)) C
        (chartData (box (Fin b) d) e (blockLabels e) C
          (l.liftChart (pin (frozen R) θ)) G) t := by
  have he := h.symm.project (index e d)
  rw [samples,samples,data_index,data_index,global_shift,free_shift] at he
  intro f
  have hz : ∀ i, (Gauge.ofVal u) ((l.base ∘ θ) i) ≤ 1 := fun _ => l.base_integral _
  rw [← shift_disc _ _ _ _ _ hz,← shift_disc _ _ _ (l.liftChart _) _ hz]
  exact he f

end Search
end WScaling.Change

end

/-
Each univariate merge step succeeds on any grid with strictly more than
the sum of the single-task degree costs. This argument does not require
an infinite field.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Param

variable {k H : Type} [Field k] {n B : ℕ}

def track (x v : Fin n → k) (i : Fin n) : Poly 1 k :=
  C (x i) + X 0 * C (v i)

theorem track_eval (x v : Fin n → k) (z : Fin 1 → k) :
    point (track x v) z = x + z 0 • v := by
  funext i
  simp [point,track]

theorem track_degree (x v : Fin n → k) (i : Fin n) :
    (track x v i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  rw [totalDegree_C]
  apply max_le (Nat.zero_le _)
  exact (totalDegree_mul _ _).trans (by simp)

def Controlled (P : (Fin n → k) → Prop) (B : ℕ) : Prop :=
  ∀ x, P x → Touch P B x

theorem Controlled.line {P : (Fin n → k) → Prop} (hp : Controlled P B)
    (x v : Fin n → k) (h : ∃ a : k, P (x + a • v)) :
    Budget (fun z : Fin 1 → k => P (x + z 0 • v)) B := by
  obtain ⟨a,ha⟩ := h
  have ht := hp (point (track x v) (fun _ => a)) (by rw [track_eval]; exact ha)
  simpa only [track_eval] using Touch.restrict _ (track_degree x v) _ ht

end WScaling.Change

end

/-
Only the free axes of a pin chart are enumerated. Each numerical list has
cardinality exactly the grid size raised to the number of free axes.
A target block e is assigned to e with the changed index adjoined. The
value task is assigned to the singleton containing the changed index.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global
open scoped Classical

variable {k : Type} [Field k] {n a d : ℕ}

def pinList (w : Set (Fin n)) (x : Fin n → k) (grid : Finset k) : List (Fin n → k) :=
  (Fintype.piFinset (fun i => if i ∈ w then {x i} else grid)).toList

theorem pinList_has {w : Set (Fin n)} {x z : Fin n → k} {grid : Finset k}
    (hz : ∀ i, z i ∈ grid) : point (pin w x) z ∈ pinList w x grid := by
  rw [pinList,Finset.mem_toList,Fintype.mem_piFinset]
  intro i
  by_cases h : i ∈ w <;> simp [point,pin,h,hz]

abbrev PinIndex (a n : ℕ) := (b : Fin (a+2)) × Block b.val (Fin n)

theorem assigned_block (e : Block a (Fin n)) (m : Fin n) :
    ∃ j : PinIndex a n, ∃ (i : Fin j.1.val) (ρ : Fin j.1.val → Option (Fin a)),
      j.2 i = m ∧ Labels e (restrict (blockLabels j.2) ρ) := by
  obtain ⟨b,hb,f,i,ρ,he,hl⟩ := cover_block e m
  exact ⟨⟨⟨b,Nat.lt_succ_of_le hb⟩,f⟩,i,ρ,he,hl⟩

def assignment (m : Fin n) : Tasks a n → PinIndex a n
  | none => ⟨⟨1,by omega⟩,singletonBlock m⟩
  | some e => (assigned_block e m).choose

def options (w : (b : ℕ) → Block b (Fin n) → Set (Fin n)) (x : Fin n → k)
    (m : Fin n) (grid : Finset k) (j : Tasks a n) :=
  pinList (w _ (assignment m j).2) x grid

end WScaling.Change

end

/-
Pulling noisy comparisons back along an ordered field embedding.
The map only needs to reflect comparisons of coefficient norms.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K L Γ Δ I U : Type} [CommRing K] [CommRing L] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ] {φ : K →+* L} {v : Gauge K Γ} {w : Gauge L Δ}

def Reflects (v : Gauge K Γ) (w : Gauge L Δ) (φ : K →+* L) : Prop :=
  ∀ x y, w (φ x) ≤ w (φ y) → v x ≤ v y

theorem Reflects.poly (h : Reflects v w φ) (I : Type) :
    Reflects (v.poly I) (w.poly I) (MvPolynomial.map φ) := by
  intro p q he
  obtain ⟨a,ha⟩ := w.attained (MvPolynomial.map φ q)
  rw [coeff_map] at ha
  apply v.gauss_le.mpr
  intro b
  apply le_trans _ (v.coeff_le q a)
  apply h
  rw [← coeff_map,← ha]
  exact (w.coeff_le _ _).trans he

theorem Reflects.eq (h : Reflects v w φ) {x y : K} (he : w (φ x) = w (φ y)) :
    v x = v y := le_antisymm (h _ _ he.le) (h _ _ he.ge)

theorem map_noise (φ : K →+* L) (y : I → MvPolynomial U K) (t : K) (f : MvPolynomial I K) :
    MvPolynomial.map (MvPolynomial.map φ) (noise C y t f) =
      noise C (MvPolynomial.map φ ∘ y) (φ t) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [noise_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X,noise_X,noise_X]
    simp only [map_add,map_mul,map_C,map_X,Function.comp_apply]

theorem Reflects.matches (h : Reflects v w φ) (y z : I → MvPolynomial U K) (t : K)
    (hm : Matches (w.poly U) C (MvPolynomial.map φ ∘ y)
      (w.poly U) C (MvPolynomial.map φ ∘ z) (φ t)) :
    Matches (v.poly U) C y (v.poly U) C z t := by
  intro f
  apply ((h.poly U).poly I).eq
  rw [map_noise,map_noise]
  exact hm _

theorem map_data (φ : K →+* L) (B : Finset (I →₀ ℕ)) (e : I → U)
    (σ : U → Option I) (x : U → MvPolynomial U K) (G : MvPolynomial U K) :
    MvPolynomial.map φ ∘ chartData B e σ C x G =
    chartData B e σ C (MvPolynomial.map φ ∘ x) (MvPolynomial.map φ G) := by
  have he : (MvPolynomial.map (σ := U) φ).comp C = C.comp φ :=
    RingHom.ext (map_C φ)
  rw [data_natural _ he]
  have hh : chart C (MvPolynomial.map φ ∘ x) σ (MvPolynomial.map φ G) =
      chart (C.comp φ) (MvPolynomial.map φ ∘ x) σ G := by
    induction G using MvPolynomial.induction_on with
    | C a => rw [map_C,chart_C,chart_C,RingHom.comp_apply]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,map_X,chart_X,chart_X]
  rw [chartData,chartData,hh]

end WScaling.Change

end

/-
Descend exact endpoint equality from a mesh field to k(t).  This permits
different extensions and different meshes at different stages of one run.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n d : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k} {l : Series r T}

theorem Series.reflects (l : Series r T) :
    Reflects (Gauge.ofVal (Time.valuation k)) (Gauge.ofVal u) l.emb :=
  fun x y => (l.emb_compare x y).mp

theorem Series.emb_eval (l : Series r T) :
    l.emb.comp (Time.model k).eval = l.eval := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,Series.eval_C,← RingHom.comp_apply,l.emb_base,l.eval_C]
  · rw [RingHom.comp_apply,Series.eval_X,l.emb_time,l.eval_X]

theorem Series.emb_chart (l : Series r T) (δ : Fin n → Poly n k) :
    MvPolynomial.map l.emb ∘ (Time.model k).liftChart δ = l.liftChart δ := by
  funext i
  rw [Function.comp_apply,Series.liftChart,Function.comp_apply,map_map,l.emb_base]
  rfl

theorem Series.emb_profile (l : Series r T) (hs : Valid (terms F) p s) :
    MvPolynomial.map l.emb (profile (Time.t k) p s.mu (MvPolynomial.map (Time.model k).base F)) =
      profile T p s.mu (MvPolynomial.map l.base F) := by
  rw [← (Time.model k).profile_lift hs,map_map,l.emb_eval,l.profile_lift hs]

theorem Series.Prepared.canonical [Fintype I] {e : I → Fin n} {σ : Fin n → Option I}
    {δ : Fin n → Poly n k} (h : l.Prepared F p s d e σ δ)
    (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d) :
    (Time.model k).Prepared F p s d e σ δ := by
  unfold Series.Prepared at h ⊢
  refine ⟨(Time.model k).raised_stage hs hd h.stage.margin,h.labels,
    (Gauge.ofVal _).gauss_C,(Time.model k).liftChart_integral _,?_⟩
  unfold OldTests Series.raised
  apply l.reflects.matches
  have he : MvPolynomial.map (σ := Fin n) l.emb ∘ X = X := funext (map_X _)
  rw [map_data,map_data,he,l.emb_chart,l.emb_profile hs,map_zpow₀,l.emb_time]
  exact h.old

end WScaling.Change

end

/-
The output orders are discovered by scanning the assigned finite samples,
independently in each peer group. No minimum over the full coefficient
space is computed. An attained reference order is a witness that the
scan succeeds. No smaller order can be observed at any sampled point.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface

variable {k A : Type} [Field k] {n a d P : ℕ}
    {F : Poly n k} {p : Weight n} {s : State n k}
    {sys : System a d A k} {θ : Fin n → k} {Q : Samples n P k}

def Limit (sys : System a d A k) (P : ℕ) : Prop :=
  ∃ B : ℕ, B * P ≤ sys.bound ∧ ∀ i, ∀ m ∈ (sys.tests i).support, WSlope.mass m ≤ B

end WScaling.Change

end

/-
A strengthened invariant retaining the actual numerical certificate. This
allows a doubling command to keep the previous center by WSlope's binary
stretching theorem.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface

variable {k A : Type} [Field k] {n a d : ℕ}
    {F : Poly n k} {p : Weight n} {s : State n k}
    {θ : Fin n → k} {b : Stored n a d A k}

structure Strong (sys : ℕ → System a d A k) (F : Poly n k) (p : Weight n)
    (s : State n k) (b : Stored n a d A k) : Prop where
  stored : WScaling.Interface.Matches F p s b
  system : b.chart.sys = sys b.prec
  certified : WSlope.Global.Certified (sys b.prec) (stateAt F p s b.prec d b.chart.point)

theorem Strong.usable {sys : ℕ → System a d A k} (h : Strong sys F p s b) : Usable F p s b := by
  refine ⟨h.stored,?_⟩
  intro _
  rw [h.system]
  exact h.certified.ready

end WScaling.Change

end
