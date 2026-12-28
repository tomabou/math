import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import WeightedEdmonds.Local.Blocks
import WeightedEdmonds.Scaling.Centers
import WeightedEdmonds.Valuation.Criteria

/-
Numerical witnesses on a polynomial chart. A coefficient of value one
stays a unit on the complement of a proper closed set of residue points.
Finite conjunctions require one product of nonzero polynomials.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss

variable {K Γ k U T : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k}

theorem eval_lift {A B : Type} [CommRing A] [CommRing B]
    (ι : A →+* B) (x : U → A) (P : MvPolynomial U A) :
    eval (ι ∘ x) (MvPolynomial.map ι P) = ι (eval x P) := by
  have he : (eval (ι ∘ x)).comp (MvPolynomial.map ι) = ι.comp (eval x) := by
    ext <;> simp
  exact DFunLike.congr_fun he P

theorem eval_integral (u : Valuation K Γ) (x : U → u.integer) (p : MvPolynomial U K) :
    u (eval (u.integer.subtype ∘ x) p) ≤ Weighted.Gauss.norm u p :=
  (Gauge.ofVal u).eval_le (Gauge.ofVal u) (RingHom.id K) (fun _ => le_rfl)
    (fun j => (x j).property) p

end WScaling.Change

end

/-
A single old determinant score on the bounded test space implies every
new valuation and differential comparison for the signed command. The
score depends on the old chart only. No extra comparison hypothesis on
the new table is needed.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss Module

variable {K Γ k I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {n d : ℕ} {T : K} {F : Poly n K} {p : Weight n} {s : State n K}
    [Fintype I] {e : I → Fin n} {σ : Fin n → Option I}
    [Fintype J] [DecidableEq J] {B : ℕ}

def SameScore (u : Valuation K Γ) (T : K) (F : Poly n K) (p : Weight n) (s : State n K)
    (d : ℕ) (e : I → Fin n) (σ : Fin n → Option I) (δ : Fin n → Poly n u.integer)
    (b : Basis J K (restrictTotalDegree (RawVars (box I d)) K B)) : Prop :=
  measure u b (Weighted.Gauss.noisy (oldTuple T F p s d e σ) (T ^ s.prec)) =
  measure u b (Weighted.Gauss.noisy (sub δ ∘ oldTuple T F p s d e σ) (T ^ s.prec))

theorem Stage.score_selected (h : Stage u T F p s d) (r : Data u k)
    (hσ : Labels e σ) (δ : Fin n → Poly n u.integer) (hx : Axes (inc u (Fin n) ∘ δ))
    (b : Basis J K (restrictTotalDegree (RawVars (box I d)) K B))
    (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card (RawVars (box I d))) d ≤ B) :
    SameScore u T F p s d e σ δ b ↔
    Selected u T F p s d e σ ((Gauge.ofVal u).poly (Fin n)) C (inc u (Fin n) ∘ δ) := by
  have hr : 1 ≤ Fintype.card (RawVars (box I d)) := Fintype.card_pos_iff.mpr
    ⟨Sum.inr ⟨0,(mem_box d _).mpr (fun _ => Nat.zero_le _)⟩⟩
  have hdeg : ∀ j i, degreeOf j (sub δ (oldTuple T F p s d e σ i)) ≤ d := by
    change ∀ j i, degreeOf j ((sub δ ∘ oldTuple T F p s d e σ) i) ≤ d
    rw [oldTuple,gauss_sub_data]
    exact hx.data_bound σ e _ _ hd
      (fun m => (profile_degree h.nz _ _ _ _).trans (h.degree m))
  rw [SameScore,r.score_noisy _ δ b (zpow_ne_zero _ h.nz) hr hd hb hdeg]
  constructor
  · intro he
    exact h.bounded_selected r hσ δ hx hd hb (fun f _ => he f)
  · intro hs f
    rw [← gauss_noisy,← gauss_noisy,oldTuple,gauss_sub_data]
    exact (hs.old f).symm

end WScaling.Change

end

/-
A scalar model for comparing polynomial t-series in WSlope with the
valued-field calculations. It consists of a coefficient section and a
nonzero element T of positive additive order. No completeness hypothesis.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K}

structure Series (r : Data u k) (T : K) where
  constants : k →+* u.integer
  lift : ∀ c, r.red (constants c) = c
  nz : T ≠ 0
  small : u T < 1

def Series.base (l : Series r T) : k →+* K := u.integer.subtype.comp l.constants

def Series.eval (l : Series r T) : _root_.Polynomial k →+* K :=
  Polynomial.eval₂RingHom l.base T

theorem Series.base_integral (l : Series r T) (a : k) : u (l.base a) ≤ 1 :=
  (l.constants a).property

theorem Series.base_unit (l : Series r T) {a : k} (ha : a ≠ 0) : u (l.base a) = 1 :=
  (r.unit (l.constants a)).mp (by rw [l.lift]; exact ha)

theorem Series.eval_C (l : Series r T) (a : k) : l.eval (Polynomial.C a) = l.base a :=
  Polynomial.eval₂_C _ _

theorem Series.eval_X (l : Series r T) : l.eval Polynomial.X = T :=
  Polynomial.eval₂_X _ _

theorem Series.eval_integral (l : Series r T) (p : _root_.Polynomial k) :
    u (l.eval p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (Gauge.ofVal u).iadd hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,l.eval_C,map_pow,l.eval_X]
    exact (Gauge.ofVal u).imul (l.base_integral _) ((Gauge.ofVal u).ipow l.small.le _)

theorem Series.red_T (l : Series r T) : r.red ⟨T,l.small.le⟩ = 0 := by
  by_contra hn
  exact l.small.ne ((r.unit _).mp hn)

theorem Series.mapped_coeffs {n : ℕ} (l : Series r T) (F : MvPolynomial (Fin n) k) :
    ConstantCoeffs u (MvPolynomial.map l.base F) := by
  intro a ha
  rw [support_map_of_injective _ l.base.injective] at ha
  rw [coeff_map]
  exact l.base_unit (mem_support_iff.mp ha)

end WScaling.Change

end

/-
A nonzero open test suffices for numerical specialization of a valid
Gauss chart. One surviving coefficient per normalized test and a single
surviving rank minor are chosen explicitly in the proof. The tests may
have arbitrarily many formal displacement variables.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss

variable {K Γ k U L T D V : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {y : L → MvPolynomial U K} {t : K}

def atPoint (u : Valuation K Γ) (x : U → u.integer) : MvPolynomial U K →+* K :=
  eval (u.integer.subtype ∘ x)

theorem atPoint_C (u : Valuation K Γ) (x : U → u.integer) :
    (atPoint u x).comp C = RingHom.id K := by
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply,atPoint,eval_C,RingHom.id_apply]

theorem atPoint_coeff (u : Valuation K Γ) (x : U → u.integer) (y : L → MvPolynomial U K)
    (t : K) (p : MvPolynomial L K) (m : L →₀ ℕ) :
    coeff m (noise (RingHom.id K) (atPoint u x ∘ y) t p) =
      atPoint u x (coeff m (noise C y t p)) := by
  rw [← noise_natural _ (atPoint_C u x),coeff_map]

theorem atPoint_integral (u : Valuation K Γ) (x : U → u.integer) (y : L → MvPolynomial U K)
    (t : K) (p : MvPolynomial L K) :
    disc (Gauge.ofVal u) (RingHom.id K) (atPoint u x ∘ y) t p ≤
      disc ((Gauge.ofVal u).poly U) C y t p := by
  apply (Gauge.ofVal u).gauss_le.mpr
  intro m
  rw [atPoint_coeff]
  exact (WScaling.Change.eval_integral u x _).trans
    (((Gauge.ofVal u).poly U).coeff_le _ _)

theorem atPoint_gradient (u : Valuation K Γ) (x : U → u.integer) (y : L → MvPolynomial U K)
    (t : K) (P : T → MvPolynomial L K) (col : D → L) :
    onCoeffs (atPoint u x) (gradient C y t P col) =
    gradient (RingHom.id K) (atPoint u x ∘ y) t P col := by
  funext i j
  rw [onCoeffs,gradient,gradient,← pderiv_map,noise_natural _ (atPoint_C _ _)]

end WScaling.Change

end

/-
A concrete t-adic model, beginning with the polynomial norm.
The value group is multiplicative, so the exponent is minus the
lowest nonvanishing power of the polynomial.
-/

noncomputable section
namespace WScaling.Change.Time
open _root_.Polynomial
open scoped Classical

abbrev Group := WithZero (Multiplicative ℤ)

variable {k : Type} [Field k]

def weight (p : _root_.Polynomial k) : Group :=
  if p = 0 then 0 else WithZero.exp (-(p.natTrailingDegree : ℤ))

theorem weight_zero : weight (0 : _root_.Polynomial k) = 0 := if_pos rfl

theorem weight_nonzero {p : _root_.Polynomial k} (hp : p ≠ 0) :
    weight p = WithZero.exp (-(p.natTrailingDegree : ℤ)) := if_neg hp

theorem weight_pos {p : _root_.Polynomial k} (hp : p ≠ 0) : 0 < weight p := by
  rw [weight_nonzero hp]
  exact WithZero.exp_pos

theorem weight_one : weight (1 : _root_.Polynomial k) = 1 := by
  rw [weight_nonzero one_ne_zero,natTrailingDegree_one]
  simp [WithZero.exp_zero]

theorem weight_C {a : k} (ha : a ≠ 0) : weight (C a) = 1 := by
  rw [weight_nonzero (C_ne_zero.mpr ha),natTrailingDegree_C]
  simp [WithZero.exp_zero]

theorem weight_X : weight (X : _root_.Polynomial k) < 1 := by
  rw [weight_nonzero X_ne_zero,natTrailingDegree_X,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  omega

theorem weight_mul (p q : _root_.Polynomial k) : weight (p*q) = weight p * weight q := by
  by_cases hp : p = 0
  · rw [hp,zero_mul,weight_zero,zero_mul]
  by_cases hq : q = 0
  · rw [hq,mul_zero,weight_zero,mul_zero]
  rw [weight_nonzero (mul_ne_zero hp hq),weight_nonzero hp,weight_nonzero hq,
    natTrailingDegree_mul hp hq,Int.natCast_add,neg_add,WithZero.exp_add]

theorem weight_add (p q : _root_.Polynomial k) : weight (p+q) ≤ max (weight p) (weight q) := by
  by_cases hp : p = 0
  · rw [hp,zero_add]; exact le_max_right _ _
  by_cases hq : q = 0
  · rw [hq,add_zero]; exact le_max_left _ _
  by_cases h : p + q = 0
  · rw [h,weight_zero]; exact (weight_pos hp).le.trans (le_max_left _ _)
  have he : min p.natTrailingDegree q.natTrailingDegree ≤ (p+q).natTrailingDegree := by
    apply le_natTrailingDegree h
    intro i hi
    rw [coeff_add,coeff_eq_zero_of_lt_natTrailingDegree (lt_min_iff.mp hi).1,
      coeff_eq_zero_of_lt_natTrailingDegree (lt_min_iff.mp hi).2,zero_add]
  rw [weight_nonzero h,weight_nonzero hp,weight_nonzero hq,le_max_iff,
    WithZero.exp_le_exp,WithZero.exp_le_exp]
  omega

end WScaling.Change.Time

end

/-
Actual numerical points on an assigned chart. In addition to the
column condition over k, this gives the numerical value of L with the
correct signed-step order and a unit value of the next profile.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss

variable {K Γ k U I S L A D V : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {n d : ℕ} {T : K} {F : Poly n K} {p : Weight n} {s : State n K}
    {ε : ℤ} {e : I → Fin n} {σ : Fin n → Option I} {x : Fin n → MvPolynomial U K}

theorem atPoint_eval (u : Valuation K Γ) (c : U → u.integer)
    (x : Fin n → MvPolynomial U K) (G : Poly n K) :
    atPoint u c (eval₂Hom C x G) = eval (atPoint u c ∘ x) G := by
  have he : (atPoint u c).comp (eval₂Hom C x) = eval (atPoint u c ∘ x) := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · rw [RingHom.comp_apply,eval₂Hom_C,eval_C,← RingHom.comp_apply,atPoint_C,RingHom.id_apply]
    · rw [RingHom.comp_apply,eval₂Hom_X',eval_X,Function.comp_apply]
  exact DFunLike.congr_fun he G

end WScaling.Change

end

/-
Coefficient descent from an arbitrary extension. No particular realization
of the primitive roots is needed. Every left inverse of the inclusion gives
the same recovered coefficients on the answers.
-/

noncomputable section
namespace WScaling.Layers
open MvPolynomial WScaling.Polynomial
variable {K L : Type} [Field K] [Field L] {n N d b : ℕ} {P : Poly n K} {w : Weight n}
variable {S : Finset ℕ} {roots : ℕ → Lˣ}

theorem map_rank_le (e : K →+* L) (A : Square N K) : (A.map e).rank ≤ A.rank := by
  obtain ⟨U,V,h⟩ := factor_width A
  have he : A.map e = (U.map e) * (V.map e) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply,congrFun (congrFun h i) j]
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
  rw [he,← width_eq_rank A]
  simpa using (Matrix.rank_mul_le_left (U.map e) (V.map e)).trans
    (Matrix.rank_le_width (U.map e))

theorem map_pencil (e : K →+* L) (A₀ : Square N K) (A : Fin n → Square N K) :
    MvPolynomial.map e (pencil A₀ A).det =
      (pencil (A₀.map e) (fun i => (A i).map e)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change MvPolynomial.map e (pencil A₀ A i j) = _
  simp only [Matrix.map_apply,pencil,Matrix.of_apply,entry,map_add,map_sum,
    map_mul,map_X,map_C]

end WScaling.Layers

end

/-
The t-adic valuation on k(t), by a quotient of polynomial norms. All
domains are fields of rational functions. Infinite series are unnecessary
for the bridge to the finite command.
-/

noncomputable section
namespace WScaling.Change.Time
open _root_.Polynomial

abbrev Q (k : Type) [Field k] := FractionRing (_root_.Polynomial k)

variable {k : Type} [Field k]

def embed : _root_.Polynomial k →+* Q k := algebraMap _ _

theorem embed_injective : Function.Injective (embed (k := k)) :=
  IsFractionRing.injective _ _

theorem embed_nz {p : _root_.Polynomial k} (hp : p ≠ 0) : embed p ≠ 0 :=
  (map_ne_zero_iff _ embed_injective).mpr hp

theorem quotient (x : Q k) : ∃ p q : _root_.Polynomial k, q ≠ 0 ∧ embed p / embed q = x := by
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (A := _root_.Polynomial k) x
  exact ⟨p,q,nonZeroDivisors.ne_zero hq,he⟩

def ratio (x : Q k) : Group :=
  weight (quotient x).choose / weight (quotient x).choose_spec.choose

theorem ratio_eq (p : _root_.Polynomial k) {q : _root_.Polynomial k} (hq : q ≠ 0) :
    ratio (embed p / embed q) = weight p / weight q := by
  let x := embed p / embed q
  let r := (quotient x).choose
  let s := (quotient x).choose_spec.choose
  have hs : s ≠ 0 := (quotient x).choose_spec.choose_spec.1
  have he : embed r / embed s = embed p / embed q := (quotient x).choose_spec.choose_spec.2
  have hh : r * q = p * s := embed_injective (by
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (embed_nz hs) (embed_nz hq)).mp he)
  apply (div_eq_div_iff (weight_pos hs).ne' (weight_pos hq).ne').mpr
  rw [← weight_mul,← weight_mul,hh]

theorem ratio_embed (p : _root_.Polynomial k) : ratio (embed p) = weight p := by
  simpa only [map_one,div_one,weight_one] using ratio_eq p one_ne_zero

theorem ratio_mul (x y : Q k) : ratio (x*y) = ratio x * ratio y := by
  obtain ⟨p,q,hq,rfl⟩ := quotient x
  obtain ⟨r,s,hs,rfl⟩ := quotient y
  rw [← mul_div_mul_comm,← map_mul,← map_mul,ratio_eq _ (mul_ne_zero hq hs),weight_mul,
    weight_mul,mul_div_mul_comm,ratio_eq _ hq,ratio_eq _ hs]

theorem ratio_add (x y : Q k) : ratio (x+y) ≤ max (ratio x) (ratio y) := by
  obtain ⟨p,q,hq,rfl⟩ := quotient x
  obtain ⟨r,s,hs,rfl⟩ := quotient y
  rw [div_add_div _ _ (embed_nz hq) (embed_nz hs),← map_mul,← map_mul,← map_add,← map_mul,
    ratio_eq _ (mul_ne_zero hq hs),ratio_eq _ hq,ratio_eq _ hs,weight_mul]
  have h := weight_add (p*s) (q*r)
  rw [weight_mul,weight_mul] at h
  apply (div_le_div_of_nonneg_right h (mul_pos (weight_pos hq) (weight_pos hs)).le).trans
  rcases le_total (weight p * weight s) (weight q * weight r) with he|he
  · rw [max_eq_right he,mul_div_mul_comm,div_self (weight_pos hq).ne',one_mul]
    exact le_max_right _ _
  · rw [max_eq_left he,mul_div_mul_comm,div_self (weight_pos hs).ne',mul_one]
    exact le_max_left _ _

def valuation (k : Type) [Field k] : Valuation (Q k) Group where
  toFun := ratio
  map_zero' := by rw [← map_zero (embed (k := k)),ratio_embed,weight_zero]
  map_one' := by rw [← map_one (embed (k := k)),ratio_embed,weight_one]
  map_mul' := ratio_mul
  map_add_le_max' := ratio_add

theorem valuation_embed (p : _root_.Polynomial k) : valuation k (embed p) = weight p :=
  ratio_embed p

end WScaling.Change.Time

end

/-
Evaluation of a single digit correction directly from the previous
evaluation procedure. Formula (1) uses two applications of interpolation,
one here and one when storing the next sparse table.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial
variable {n d p p' : ℕ} {K : Type} [Field K]
variable {F : Poly n K} {u : Weight n} {s : State n K}
variable {Q : Samples n p K} {e : ℤ}

def window (p : ℕ) (L : Laurent n K) : Family n p K :=
  fun j => L (j.val:ℤ)

def current (F : Poly n K) (u : Weight n) (mu : ℤ) (p : ℕ) : Family n p K :=
  window p (normalized u mu F)

theorem current_degree (h : ∀ i, degreeOf i F ≤ d) (u : Weight n) (mu : ℤ) (p : ℕ) :
    PerDegree d (current F u mu p) :=
  fun b i => ((normalized_degrees u mu F b.val).2 i).trans (h i)

theorem intermediate_mask (z : Nodes d K) (i : Fin n)
    (h : ∀ b, degreeOf b F ≤ d) (u : Weight n) (s : State n K) (e j : ℤ) :
    intermediate F u s d i e j =
      ∑ k : Fin (d+1), mask z i k (normalized u s.mu F (j - jump d e k)) := by
  apply MvPolynomial.ext
  intro a
  rw [intermediate_coeff, coeff_sum]
  have he (k : Fin (d+1)) := mask_coeff z i k (normalized u s.mu F (j - jump d e k)) a
    (((normalized_degrees _ _ _ _).2 i).trans (h i))
  simp only [he]
  by_cases ha : a i ≤ d
  · let k : Fin (d+1) := ⟨a i, by omega⟩
    rw [Fintype.sum_eq_single k]
    · rw [if_pos (show (k:ℕ) = a i from rfl)]
    · intro b hb
      exact if_neg (show (b:ℕ) ≠ a i from fun he' => hb (Fin.ext he'))
  · have hn : a ∉ F.support := fun hm => ha ((monomial_le_degreeOf i hm).trans (h i))
    simp [normalized_coeff, notMem_support_iff.mp hn]

end WScaling.Interface

end

/-
Sparse coefficient extraction by applying d+1-point interpolation only
in a prescribed set of variables. Evaluating with all other coordinates
zero removes every monomial not detected by that restricted set.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial
variable {n d : ℕ} {K : Type} [Field K]

def select (z : Nodes d K) (a : Fin n → Fin (d+1)) (F : Poly n K) :
    List (Fin n) → Poly n K
  | [] => F
  | i :: is => mask z i (a i) (select z a F is)

def sampleSelect (z : Nodes d K) (a : Fin n → Fin (d+1)) (Q : (Fin n → K) → K) :
    List (Fin n) → (Fin n → K) → K
  | [] => Q
  | i :: is => sampleMask z i (a i) (sampleSelect z a Q is)

theorem select_eval (z : Nodes d K) (a : Fin n → Fin (d+1)) (F : Poly n K)
    (is : List (Fin n)) :
    (fun x => eval x (select z a F is)) = sampleSelect z a (fun x => eval x F) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    funext x
    rw [select, mask_eval, ih, sampleSelect]

theorem select_degree (z : Nodes d K) (a : Fin n → Fin (d+1)) (F : Poly n K)
    (h : ∀ i, degreeOf i F ≤ d) (is : List (Fin n)) : ∀ i, degreeOf i (select z a F is) ≤ d := by
  induction is with
  | nil => exact h
  | cons i is ih =>
    intro j
    exact (mask_degree _ _ _ _ j (ih i)).trans (ih j)

theorem select_coeff (z : Nodes d K) (a : Fin n → Fin (d+1)) (F : Poly n K)
    (h : ∀ i, degreeOf i F ≤ d) (is : List (Fin n)) (b : Mon n) :
    coeff b (select z a F is) = if ∀ i ∈ is, (a i:ℕ) = b i then coeff b F else 0 := by
  induction is with
  | nil => simp [select]
  | cons i is ih =>
    rw [select, mask_coeff _ _ _ _ _ (select_degree z a F h is i), ih]
    simp only [List.forall_mem_cons]
    split <;> simp_all

def onSet (is : List (Fin n)) : Fin n → K := fun i => if i ∈ is then 1 else 0

theorem evaluate_on_set (is : List (Fin n)) (p : Poly n K) (b : Mon n)
    (hb : ∀ i, i ∉ is → b i = 0)
    (hp : ∀ a ∈ p.support, ∀ i ∈ is, b i = a i) :
    eval (onSet is) p = coeff b p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [Finset.sum_eq_single b]
  · rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have ho : ∏ i, (onSet is i : K) ^ b i = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ is
      · simp [onSet,hi]
      · rw [hb i hi, pow_zero]
    rw [ho,mul_one]
  · intro a ha hne
    have hx : ∃ i, i ∉ is ∧ a i ≠ 0 := by
      by_contra! h
      apply hne
      ext i
      by_cases hi : i ∈ is
      · exact (hp a ha i hi).symm
      · rw [hb i hi, h i hi]
    obtain ⟨i,hi,han⟩ := hx
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have hz : (onSet is i : K) ^ a i = 0 := by simp [onSet,hi,zero_pow han]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  · intro hn
    simp [notMem_support_iff.mp hn]

/-- The number of recursive branches is d+1 and the depth is is.length. -/
def readCoefficient (z : Nodes d K) (a : Fin n → Fin (d+1)) (is : List (Fin n))
    (Q : (Fin n → K) → K) : K := sampleSelect z a Q is (onSet is)

theorem readCoefficient_eq (z : Nodes d K) (a : Fin n → Fin (d+1))
    (is : List (Fin n)) (F : Poly n K) (b : Mon n)
    (h : ∀ i, degreeOf i F ≤ d) (hb : ∀ i, i ∉ is → b i = 0)
    (he : ∀ i, (a i:ℕ) = b i) :
    readCoefficient z a is (fun x => eval x F) = coeff b F := by
  have hp : ∀ u ∈ (select z a F is).support, ∀ i ∈ is, b i = u i := by
    intro u hu
    have hv := mem_support_iff.mp hu
    rw [select_coeff z a F h is u] at hv
    split at hv
    next hx => exact fun i hi => (he i).symm.trans (hx i hi)
    next => contradiction
  rw [readCoefficient, ← select_eval]
  dsimp only
  rw [evaluate_on_set _ _ _ hb hp, select_coeff _ _ _ h, if_pos (fun i _ => he i)]

end WScaling.Interface

end

/-
A rational function of nonnegative t-adic order is congruent to a
constant modulo positive order. Its residue is obtained by one coefficient
of the numerator and the trailing coefficient of the denominator.
-/

noncomputable section
namespace WScaling.Change.Time
open _root_.Polynomial

variable {k : Type} [Field k]

theorem below_order {p q : _root_.Polynomial k} (hq : q ≠ 0)
    (hp : weight p ≤ weight q) (i : ℕ) (hi : i < q.natTrailingDegree) :
    p.coeff i = 0 := by
  by_cases h : p = 0
  · simp [h]
  rw [weight_nonzero h,weight_nonzero hq,WithZero.exp_le_exp] at hp
  exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)

theorem cancel_order {p q : _root_.Polynomial k} (hq : q ≠ 0)
    (hp : weight p ≤ weight q) : ∃ c : k, weight (p - q*C c) < weight q := by
  let d := q.natTrailingDegree
  let c := p.coeff d / q.coeff d
  have hz : q.coeff d ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hq
  refine ⟨c,?_⟩
  by_cases h : p - q*C c = 0
  · rw [h,weight_zero]; exact weight_pos hq
  have hh : d+1 ≤ (p - q*C c).natTrailingDegree := by
    apply le_natTrailingDegree h
    intro i hi
    rw [coeff_sub,coeff_mul_C]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|he
    · rw [below_order hq hp i hlt,coeff_eq_zero_of_lt_natTrailingDegree (p := q) hlt,
        zero_mul,sub_zero]
    · rw [he,show c = p.coeff d / q.coeff d from rfl,mul_div_cancel₀ _ hz,sub_self]
  rw [weight_nonzero h,weight_nonzero hq,WithZero.exp_lt_exp]
  change q.natTrailingDegree + 1 ≤ _ at hh
  omega

def base (k : Type) [Field k] : k →+* Q k := embed.comp C

theorem base_unit {a : k} (ha : a ≠ 0) : valuation k (base k a) = 1 := by
  rw [base,RingHom.comp_apply,valuation_embed,weight_C ha]

theorem base_integral (a : k) : valuation k (base k a) ≤ 1 := by
  by_cases h : a = 0
  · rw [h,map_zero,map_zero]; exact zero_le'
  exact (base_unit h).le

theorem approximation (x : (valuation k).integer) :
    ∃ c : k, valuation k (x.val - base k c) < 1 := by
  have hx : valuation k x.val ≤ 1 := x.property
  obtain ⟨p,q,hq,he⟩ := quotient x.val
  rw [← he,Valuation.map_div,valuation_embed,valuation_embed,div_le_one₀ (weight_pos hq)] at hx
  obtain ⟨c,hc⟩ := cancel_order hq hx
  refine ⟨c,?_⟩
  rw [← he,base,RingHom.comp_apply,div_sub' (embed_nz hq),← map_mul,← map_sub,
    Valuation.map_div,valuation_embed,valuation_embed,div_lt_one₀ (weight_pos hq)]
  exact hc

end WScaling.Change.Time

end

/-
Zero-weight initialization, propagation of queries through doubling and
trimming. Also a full-grid witness for the loss contract, useful when the
number of labels is small.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial
variable {n d p p' : ℕ} {K : Type} [Field K]
variable {F : Poly n K} {u : Weight n} {mu : ℤ} {Q : Samples n p K}

def seed (n d : ℕ) : ℕ := n*d+1

theorem seed_eq (n d : ℕ) : (seed n d : ℤ) = budget n d := by
  simp [seed, budget]

def startSamples (p : ℕ) (evaluate : (Fin n → K) → K) : Samples n p K :=
  fun x b => if b.val = 0 then evaluate x else 0

theorem startSamples_eq (p : ℕ) (evaluate : (Fin n → K) → K)
    (h : ∀ x, evaluate x = eval x F) :
    Evaluates (current F (fun _ => 0) 0 p) (startSamples p evaluate) := by
  intro x b
  have he : current F (fun _ => 0) 0 p b = if b.val = 0 then F else 0 := by
    apply MvPolynomial.ext
    intro a
    rw [current, window, normalized_coeff, dot_zero]
    by_cases hb : b.val = 0
    · simp [hb]
    · simp [hb, show (0:ℤ) ≠ b.val by omega]
  rw [startSamples, he, h]
  split <;> simp

end WScaling.Interface

end

/-
Bridge to the local reconstruction formalization. A sparse table at any
specified center is produced directly from point queries. Each requested
coefficient uses at most s active coordinates in the interpolation.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial WSlope.Global
variable {n d p : ℕ} {K : Type} [Field K]

theorem shift_degree (c : Fin n → K) (F : Poly n K) (i : Fin n) :
    degreeOf i (WeightedCube.shift c F) ≤ degreeOf i F := by
  conv_lhs => rw [F.as_sum, map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro a ha
  exact (WSlope.shift_monomial_degree c a (coeff a F) i).trans (monomial_le_degreeOf i ha)

theorem shift_eval (c x : Fin n → K) (F : Poly n K) :
    eval x (WeightedCube.shift c F) = eval (x+c) F := by
  rw [WeightedCube.shift, eval_substitution]
  simp [Pi.add_def]

end WScaling.Interface

end

/-
The coefficient field is exactly the residue field. This supplies the
Series data unconditionally for every ground field k and positive order
parameter T equal to the image of the time variable.
-/

noncomputable section
namespace WScaling.Change.Time
open _root_.Polynomial

variable {k : Type} [Field k]

def residue (x : (valuation k).integer) : k := (approximation x).choose

theorem near (x : (valuation k).integer) : valuation k (x.val - base k (residue x)) < 1 :=
  (approximation x).choose_spec

theorem residue_eq {x : (valuation k).integer} {a : k}
    (h : valuation k (x.val - base k a) < 1) : residue x = a := by
  by_contra hn
  have hu := base_unit (sub_ne_zero.mpr hn)
  have ht := ((valuation k).map_sub _ _).trans_lt (max_lt h (near x))
  rw [sub_sub_sub_cancel_left,← map_sub,hu] at ht
  exact lt_irrefl _ ht

theorem residue_add (x y : (valuation k).integer) :
    residue (x+y) = residue x + residue y := by
  apply residue_eq
  rw [map_add]
  change valuation k (x.val + y.val - _) < 1
  rw [add_sub_add_comm]
  exact ((valuation k).map_add _ _).trans_lt (max_lt (near x) (near y))

theorem residue_mul (x y : (valuation k).integer) :
    residue (x*y) = residue x * residue y := by
  apply residue_eq
  rw [map_mul]
  change valuation k (x.val * y.val - _) < 1
  let a := base k (residue x)
  let b := base k (residue y)
  have he : x.val * y.val - a * b =
      (x.val - a)*y.val + a*(y.val - b) := by
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
  rw [he]
  apply ((valuation k).map_add _ _).trans_lt
  rw [Valuation.map_mul,Valuation.map_mul]
  exact max_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le' (near x) y.property)
    (mul_lt_one_of_nonneg_of_lt_one_right (base_integral _) zero_le' (near y))

def constants (k : Type) [Field k] : k →+* (valuation k).integer :=
  (base k).codRestrict _ base_integral

theorem residue_constants (a : k) : residue (constants k a) = a := by
  apply residue_eq
  change valuation k (base k a - base k a) < 1
  rw [sub_self,map_zero]
  exact zero_lt_one

def reduction (k : Type) [Field k] : (valuation k).integer →+* k where
  toFun := residue
  map_one' := by simpa only [map_one] using residue_constants (1 : k)
  map_zero' := by simpa only [map_zero] using residue_constants (0 : k)
  map_add' := residue_add
  map_mul' := residue_mul

theorem residue_unit (x : (valuation k).integer) :
    reduction k x ≠ 0 ↔ valuation k x.val = 1 := by
  have hx : valuation k x.val ≤ 1 := x.property
  change residue x ≠ 0 ↔ _
  constructor
  · intro hn
    apply le_antisymm hx
    by_contra! h
    exact hn (residue_eq (by rw [map_zero,sub_zero]; exact h))
  · intro h hz
    have hh := near x
    rw [hz,map_zero,sub_zero,h] at hh
    exact lt_irrefl _ hh

def data (k : Type) [Field k] : Weighted.Gauss.Data (valuation k) k :=
  ⟨reduction k,fun a => ⟨constants k a,residue_constants _⟩,residue_unit⟩

def t (k : Type) [Field k] : Q k := embed X

def model (k : Type) [Field k] : Series (data k) (t k) :=
  ⟨constants k,residue_constants,embed_nz X_ne_zero,by rw [t,valuation_embed]; exact weight_X⟩

end WScaling.Change.Time

end

/-
Numerical command semantics. The only input-dependent quantities are
the old point evaluator, its integer shift and precision, and a finite
list of locations for a digit correction. The meaning of these data is
compared to the reference states from the coefficient proof.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial
variable {n d : ℕ} {K : Type} [Field K]
variable {F : Poly n K} {u : Weight n} {s : State n K}

structure Frame (n : ℕ) (K : Type) where
  mu : ℤ
  prec : ℕ
  sample : Samples n prec K

def Fits (F : Poly n K) (u : Weight n) (s : State n K) (q : Frame n K) : Prop :=
  q.mu = s.mu ∧ s.prec = q.prec ∧ Evaluates (current F u s.mu q.prec) q.sample

end WScaling.Interface

end

/-
Sparse implementation of the numerical query interface. After one command
the old evaluator is replaced by an interpolated coefficient table. No
coefficient list or old evaluator forms part of a stored state.
-/

noncomputable section
namespace WScaling.Interface
open WScaling.Polynomial WSlope.Global
variable {n s d p : ℕ} {ι K : Type} [Field K]

structure Chart (n s d : ℕ) (ι K : Type) [Field K] where
  sys : System s d ι K
  point : Fin n → K

structure Stored (n s d : ℕ) (ι K : Type) [Field K] where
  mu : ℤ
  prec : ℕ
  chart : Chart n s d ι K
  table : Sparse prec s d (Fin n) K

def Matches (F : Poly n K) (u : Weight n) (v : State n K) (a : Stored n s d ι K) : Prop :=
  a.mu = v.mu ∧ v.prec = a.prec ∧
  a.table = snapshot s d a.chart.point (current F u v.mu a.prec)

/-- Numerical center hypotheses plus the lower-bound hypotheses along
the formal paths, exactly as in the local reconstruction theorem. -/
def Prepared (F : Poly n K) (u : Weight n) (v : State n K) (a : Stored n s d ι K) : Prop :=
  s < Fintype.card (Fin n) →
    Ready a.chart.sys (coefficients d a.chart.point (current F u v.mu a.prec))

variable {F : Poly n K} {u : Weight n} {v : State n K}

variable [DecidableEq K] [Fintype ι] [DecidableEq ι]

def recall (a : Stored n s d ι K) : Frame n K :=
  ⟨a.mu, a.prec, oracle a.chart.sys a.chart.point a.table⟩

theorem recall_fits (h : ∀ i, MvPolynomial.degreeOf i F ≤ d) {a : Stored n s d ι K}
    (ha : Matches F u v a) (hr : Prepared F u v a) : Fits F u v (recall a) := by
  refine ⟨ha.1, ha.2.1, ?_⟩
  intro x b
  simp only [recall, ha.2.2]
  exact oracle_eq _ _ _ (current_degree h _ _ _) hr x b

end WScaling.Interface

end
