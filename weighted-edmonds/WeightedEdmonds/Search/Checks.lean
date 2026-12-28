import WeightedEdmonds.Model.PolynomialRing
import WeightedEdmonds.Search.Trials
import WeightedEdmonds.Tables.Evaluation

/-!
# Runtime access to points, old samples and permanent tests

No oracle is added to the cost model. Each access assumption in this
file is a uniform program statement, stable under input extension.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial
open WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {S : Spec} {X Y I : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)} {n g prec : X → ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {guard : (x : X) → Guard (n x) (S.k (χ x))} {A : (x : X) → Finset (Fin (n x))}
    {t : ℕ} {a : (x : X) → Fin t ≃ A x}
    {b : (x : X) → Fin (n x) → S.k (χ x)}

def OldEval (E : Env S χ) (q : (x : X) → Family (n x) (prec x) (S.k (χ x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ b : (y : Y) → Fin (n (σ y)) → S.k (χ (σ y)), Center D b →
    ∀ i : (y : Y) → Fin (prec (σ y)), N D (fun y ↦ (i y).val) →
      F D (fun y ↦ eval (b y) (q (σ y) (i y)))

theorem OldEval.comp (h : OldEval E q) (e : From E σ D) :
    OldEval D (fun y ↦ q (σ y)) := fun f ↦ h (e.trans f)

def GuardTest (E : Env S χ) (guard : (x : X) → Guard (n x) (S.k (χ x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ b : (y : Y) → Fin (n (σ y)) → S.k (χ (σ y)), Center D b →
    B D (fun y ↦ ∀ i, eval (b y) ((guard (σ y)).f i) ≠ 0)

/-- A bounded set supplied by a tuple of distinct labels. -/
def Numbered (E : Env S χ) (a : (x : X) → Fin t ≃ A x) : Prop :=
  ∀ j, N E (fun x ↦ (a x j).val.val)

omit [Work S] in
theorem Numbered.comp (h : Numbered E a) (e : From E σ D) :
    Numbered D (fun y ↦ a (σ y)) := fun j ↦ (h j).comp e

/-- Access by membership, convenient when the cardinality is not fixed. -/
def Members (E : Env S χ) (A : (x : X) → Finset (Fin (n x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y ↦ (i y).val) →
      B D (fun y ↦ i y ∈ A (σ y))

omit [Work S] in
theorem Members.comp (h : Members E A) (e : From E σ D) :
    Members D (fun y ↦ A (σ y)) := fun f ↦ h (e.trans f)

omit [Work S] in
theorem Numbered.members (h : Numbered E a) : Members E A := by
  intro Y σ D e i hi
  have hm : B D (fun y ↦ ∃ j, (a (σ y) j).val = i y) :=
    B.ex_const fun j ↦ (((h j).comp e).eq hi).congr fun _ ↦ Fin.ext_iff.symm
  apply hm.congr
  intro y
  constructor
  · rintro ⟨j,hj⟩
    exact hj ▸ (a (σ y) j).property
  · intro hi
    obtain ⟨j,hj⟩ := (a (σ y)).surjective ⟨_,hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem cost_put (ha : Numbered E a) (hb : Center E b)
    {v : (x : X) → Fin t → S.k (χ x)} (hv : ∀ j, F E (fun x ↦ v x j)) :
    Center E (fun x ↦ put (a x) (b x) (v x)) := by
  intro Y σ D e i hi
  simp only [put_sum,Fin.ext_iff]
  apply (hb e i hi).add
  exact F.sum_const (fun j ↦ F.branch (((ha j).comp e).eq hi) ((hv j).comp e) F.zero)

end UValueSearch

end

/-!
# Costed extraction of a coefficient on a bounded block

Interpolation is unrolled along the supplied order of the labels. There
is no sorting step and no access to the terms of the ambient polynomial.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial
open WScaling.Change.Search WScaling.Interface WeightedCube.Carrier WeightedCube.Table
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {n prec : X → ℕ} {d t : ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {A : (x : X) → Finset (Fin (n x))} {a : (x : X) → Fin t ≃ A x}
    {b v : (x : X) → Fin (n x) → S.k (χ x)}
    {i : (x : X) → Fin (prec x)}

theorem inverse_nodes (u v : Fin (d+1)) :
    F E (fun x ↦ (powers (nodes (S.H (χ x)) d : Nodes d (S.k (χ x))))⁻¹ u v) := by
  apply UCost.Local.inverseFixed
  intro i j
  exact (F.grid (.const i.val)).pow_const j.val

theorem cost_vary (hA : Members E A) (hb : Center E b) (hv : Center E v) :
    Center E (fun x ↦ vary (A x) (b x) (v x)) := by
  intro Y σ D e j hj
  exact (hb e j hj).add (F.branch (hA e j hj) (hv e j hj) F.zero)

theorem cost_scaleAt (hv : Center E v) {j : (x : X) → Fin (n x)}
    (hj : N E (fun x ↦ (j x).val)) {z : (x : X) → S.k (χ x)} (hz : F E z) :
    Center E (fun x ↦ scaleAt (v x) (j x) (z x)) := by
  intro Y σ D e j' hj'
  simp only [scaleAt,Fin.ext_iff]
  exact (F.branch ((hj.comp e).eq hj') (hz.comp e) F.one).mul (hv e j' hj')

theorem cost_onSet (ha : Numbered E a) :
    Center E (fun x ↦ (onSet (labelsOf (a x) (List.finRange t)) : Fin (n x) → S.k (χ x))) := by
  intro Y σ D e j hj
  simp only [onSet,labelsOf_mem]
  exact F.branch (ha.members e j hj) F.one F.zero

theorem select_cost (hq : OldEval E q) (hb : Center E b) (ha : Numbered E a)
    (hi : N E (fun x ↦ (i x).val)) (α : Fin t → Fin (d+1)) (L : List (Fin t))
    (hv : Center E v) :
    F E (fun x ↦ sampleSelect (nodes (S.H (χ x)) d) (digits (A x) (ofTuple (a x) α))
      (fun y ↦ eval (vary (A x) (b x) y) (q x (i x))) (labelsOf (a x) L) (v x)) := by
  induction L generalizing v with
  | nil => exact hq (.refl E) _ (cost_vary ha.members hb hv) i hi
  | cons j L ih =>
    simp only [labelsOf,List.map_cons,sampleSelect,sampleMask,ofTuple_apply]
    apply F.sum_const
    intro m
    exact (inverse_nodes (α j) m).mul
      (ih (cost_scaleAt hv (j := fun x ↦ (a x j).val) (ha j) (F.grid (.const m.val))))

theorem row_cost (hq : OldEval E q) (hd : ∀ x, PerDegree d (q x))
    (hb : Center E b) (ha : Numbered E a)
    (hi : N E (fun x ↦ (i x).val)) (α : Fin t → Fin (d+1)) :
    F E (fun x ↦ data (A x) d (b x) (q x (i x)) (.inl (ofTuple (a x) α))) := by
  apply (select_cost (v := fun x ↦ onSet (labelsOf (a x) (List.finRange t))) hq hb ha (i := i) hi α (List.finRange t) (cost_onSet ha)).congr
  intro x
  simp_rw [← vary_eval (A x) (b x)]
  have h : Bounded d (q x (i x)) := hd x (i x)
  exact readCoefficient_eq _ _ _ _ _ (h.local _ (active_distinct (A x)) _)
    (fun j hj ↦ exponent_support _ _ _ _ (mt (labelsOf_mem (a x) j).mpr hj))
    (digits_val (A x) _)

end UValueSearch

end

/-!
# Costed entry, monomial and determinant arithmetic

All polynomials used in this step are over the working field k. Fixed
row indices are unrolled. The grid indices, displacement labels, input
values and lengths of univariate coefficient arrays are variable.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier
open WScaling.Change.Search WScaling.Interface
open scoped Classical
attribute [local instance] testFinite

variable {S : Spec} {X Y I : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)}
    {n prec g m : X → ℕ} {d t w B : ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {A R : (x : X) → Finset (Fin (n x))}
    {a : (x : X) → Fin t ≃ A x} {r : (x : X) → Fin w ≃ R x}
    {b : (x : X) → Fin (n x) → S.k (χ x)}
    {c : (x : X) → Cell t w d B → Fin (g x)}

structure Access (E : Env S χ) (d : ℕ) (q : (x : X) → Family (n x) (prec x) (S.k (χ x))) : Prop where
  prec : N E prec
  eval : OldEval E q
  degree : ∀ x, PerDegree d (q x)

theorem Access.comp (h : Access E d q) (e : From E σ D) :
    Access D d (fun y ↦ q (σ y)) :=
  ⟨h.prec.comp e,OldEval.comp h.eval e,fun _ ↦ h.degree _⟩

def Digits (E : Env S χ) (c : (x : X) → I → Fin (g x)) :=
  ∀ j, N E (fun x ↦ (c x j).val)

omit [Work S] in
theorem Digits.comp {c : (x : X) → I → Fin (g x)} (h : Digits E c) (e : From E σ D) :
    Digits D (fun y ↦ c (σ y)) := fun j ↦ (h j).comp e

def Points (E : Env S χ) (y : (x : X) → Pool (Fin (n x)) (S.k (χ x)) (m x)) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i : (z : Y) → Fin (m (σ z)), N D (fun z ↦ (i z).val) →
      Center D (fun z ↦ y (σ z) (i z))

variable {y : (x : X) → Pool (Fin (n x)) (S.k (χ x)) (m x)}

theorem Points.comp (h : Points E y) (e : From E σ D) :
    Points D (fun z ↦ y (σ z)) := fun f ↦ h (e.trans f)

theorem Access.entry (h : Access E d q) (ha : Numbered E a)
    (hb : Center E b) (i : Wire t d) :
    CP E (fun x ↦ polRows (A x) (b x) (q x) d (wire d (a x) i)) := by
  cases i with
  | inr j => exact CP.C (hb (.refl E) _ (ha j))
  | inl α =>
    change CP E (fun x ↦ polRows (A x) (b x) (q x) d (.inl (ofTuple (a x) α)))
    refine ⟨⟨prec,h.prec,fun _ ↦ polRows_degree ..⟩,?_⟩
    intro Y σ D e i hi
    apply F.split (hi.lt (h.prec.comp e))
    · intro Z τ U f hτ
      let j := fun z ↦ (⟨i (τ z),hτ z⟩ : Fin (prec (σ (τ z))))
      apply (row_cost (q := fun z ↦ q (σ (τ z))) (b := fun z ↦ b (σ (τ z))) (i := j) (OldEval.comp h.eval (e.trans f)) (fun _ ↦ h.degree _)
        (hb.comp (e.trans f)) (ha.comp (e.trans f)) (hi.comp f) α).congr
      intro z
      rw [polRows_coeff,dif_pos (hτ z)]
    · intro Z τ U f hτ
      exact F.zero.congr fun z ↦ by rw [polRows_coeff,dif_neg (hτ z)]

theorem Access.numeric (h : Access E d q) (ha : Numbered E a)
    (hc : Digits E c) {z : (x : X) → Port t d B → Option (Fin (n x) → S.k (χ x))}
    (hz : ∀ j, Center E (fun x ↦ location (r x) (b x) (node (S.H (χ x)) (g x)) (z x j) (c x) j)) :
    CP E (fun x ↦ (ValueSearch.numeric (a x) (r x) (b x) (q x)
      (node (S.H (χ x)) (g x)) (z x) (c x)).det) := by
  apply CP.det
  intro i j
  simp only [ValueSearch.numeric,powersMatrix,Matrix.of_apply]
  apply CP.prod_const
  intro m
  apply CP.pow_const
  exact (h.entry ha (hz j) m).add
    ((CP.X_pow h.prec).mul (CP.C (UCost.F.grid (hc (j,.inr m)))))

theorem Access.basic (h : Access E d q) (ha : Numbered E a)
    (hr : Numbered E r) (hb : Center E b) (hc : Digits E c) :
    CP E (fun x ↦ (ValueSearch.basic d B (a x) (r x) (b x) (q x)
      (node (S.H (χ x)) (g x)) (c x)).det) := by
  apply h.numeric ha hc
  intro j
  exact cost_put hr hb (fun i ↦ UCost.F.grid (hc (j,.inl i)))

theorem Access.picked (h : Access E d q) (ha : Numbered E a) (hr : Numbered E r)
    (hb : Center E b) (hy : Points E y)
    {f : (x : X) → Port t d B ↪ Fin (m x)} (hf : ∀ j, N E (fun x ↦ (f x j).val))
    (F : Finset (Port t d B)) (hc : Digits E c) :
    CP E (fun x ↦ (ValueSearch.picked d B (a x) (r x) (b x) (q x)
      (node (S.H (χ x)) (g x)) (y x) (f x) F (c x)).det) := by
  apply h.numeric ha hc
  intro j
  by_cases hj : j ∈ F
  · simp only [if_pos hj,location,Option.getD_some]
    exact hy (.refl E) _ (hf j)
  · simp only [if_neg hj,location,Option.getD_none]
    exact cost_put hr hb (fun i ↦ UCost.F.grid (hc (j,.inl i)))

end UValueSearch

end

/-!
# Enumeration of rows and masks of fixed shape

A tuple indexed by a finite *fixed* type is encoded as one mixed-radix
integer. Embedding constraints are verified by pairwise comparisons.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost WeightedCube.Carrier
open scoped Classical
attribute [local instance] testFinite

variable {S : Spec} {X I : Type} {χ : X → S.I} {E : Env S χ} [Fintype I]
    {n : X → ℕ} {p : (x : X) → (I → Fin (n x)) → Prop}

theorem ex_digits (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → I → Fin (n (σ y)), Digits D i →
        B D (fun y ↦ p (σ y) (i y))) :
    B E (fun x ↦ ∃ i, p x i) := by
  let e := Fintype.equivFin I
  apply B.congr (p := fun x ↦ ∃ i : Fin (Fintype.card I) → Fin (n x), p x (i ∘ e))
  · apply B.ex_tuple hn
    intro Y σ D f i hi
    exact hp f (fun y ↦ i y ∘ e) (fun j ↦ hi (e j))
  · intro x
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,h⟩
    · rintro ⟨i,h⟩
      exact ⟨i ∘ e.symm,by simpa [Function.comp_assoc] using h⟩

theorem all_digits (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → I → Fin (n (σ y)), Digits D i →
        B D (fun y ↦ p (σ y) (i y))) :
    B E (fun x ↦ ∀ i, p x i) :=
  (ex_digits hn (p := fun x i ↦ ¬ p x i) (fun e i hi ↦ (hp e i hi).not)).not.congr
    fun _ ↦ by simp

theorem Digits.inj {f : (x : X) → I → Fin (n x)} (h : Digits E f) :
    B E (fun x ↦ Function.Injective (f x)) := by
  have h' : B E (fun x ↦ ∀ i j, (f x i).val = (f x j).val → i = j) :=
    B.all_const (fun i ↦ B.all_const (fun j ↦ ((h i).eq (h j)).imp (.const _)))
  exact h'.congr fun _ ↦ ⟨fun e _ _ g ↦ e _ _ (congrArg Fin.val g),fun e _ _ g ↦ e (Fin.ext g)⟩

variable {p' : (x : X) → (I ↪ Fin (n x)) → Prop}

theorem ex_inj (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → I ↪ Fin (n (σ y)), (∀ j, N D (fun y ↦ (i y j).val)) →
        B D (fun y ↦ p' (σ y) (i y))) :
    B E (fun x ↦ ∃ i, p' x i) := by
  have h : B E (fun x ↦ ∃ i : I → Fin (n x), ∃ hi : Function.Injective i, p' x ⟨i,hi⟩) := by
    apply ex_digits hn
    intro Y σ D e i hi
    apply B.split hi.inj
    · intro Z τ U f hj
      apply (hp (e.trans f) (fun z ↦ ⟨i (τ z),hj z⟩) (hi.comp f)).congr
      exact fun z ↦ ⟨fun g ↦ ⟨hj z,g⟩,fun ⟨_,g⟩ ↦ g⟩
    · intro Z τ U f hj
      exact (B.const False).congr fun z ↦ ⟨False.elim,fun ⟨g,_⟩ ↦ hj z g⟩
  exact h.congr fun _ ↦
    ⟨fun ⟨i,hi,hg⟩ ↦ ⟨⟨i,hi⟩,hg⟩,fun ⟨i,hg⟩ ↦ ⟨i,i.injective,hg⟩⟩

variable {L : S.I → Type} [∀ i, Field (L i)] {m : X → ℕ} {d t b : ℕ}
    {A : (x : X) → Finset (Fin (n x))} (a : (x : X) → Fin t ≃ A x)
    {Q : (x : X) → Mask (standardObserver (L (χ x)) d (A x) b) (m x) → Prop}

theorem ex_masks (hm : N E m)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Port t d b ↪ Fin (m (σ y)), (∀ j, N D (fun y ↦ (i y j).val)) →
        ∀ F : Finset (Port t d b),
          B D (fun y ↦ Q (σ y) (pattern (L (χ (σ y))) d b (m (σ y)) (a (σ y)) (i y,F)))) :
    B E (fun x ↦ ∃ i, Q x i) := by
  apply B.congr (p := fun x ↦ ∃ i F, Q x (pattern (L (χ x)) d b (m x) (a x) (i,F)))
  · apply ex_inj hm
    intro Y σ D e i hi
    exact B.ex_const (hp e i hi)
  · intro x
    rw [← (pattern (L (χ x)) d b (m x) (a x)).exists_congr_right]
    exact ⟨fun ⟨i,F,h⟩ ↦ ⟨(i,F),h⟩,fun ⟨⟨i,F⟩,h⟩ ↦ ⟨i,F,h⟩⟩

theorem all_masks (hm : N E m)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Port t d b ↪ Fin (m (σ y)), (∀ j, N D (fun y ↦ (i y j).val)) →
        ∀ F : Finset (Port t d b),
          B D (fun y ↦ Q (σ y) (pattern (L (χ (σ y))) d b (m (σ y)) (a (σ y)) (i y,F)))) :
    B E (fun x ↦ ∀ i, Q x i) :=
  (ex_masks a hm (Q := fun x i ↦ ¬ Q x i) (fun e i hi F ↦ (hp e i hi F).not)).not.congr
    fun _ ↦ by simp

end UValueSearch

end

/-!
# Uniform polynomial implementation of the numerical predicates

The recursion in these proofs never reads a matrix of formal chart
coefficients. Instead it enumerates bounded tuples of small grid indices
and compares the orders of the resulting univariate determinants.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical
attribute [local instance] testFinite

variable {S : Spec} {X Y : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)}
    {n prec g m : X → ℕ} {d t w w' b : ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {A R R' : (x : X) → Finset (Fin (n x))}
    {a : (x : X) → Fin t ≃ A x}
    {r : (x : X) → Fin w ≃ R x} {r' : (x : X) → Fin w' ≃ R' x}
    {x₁ x₂ : (x : X) → Fin (n x) → S.k (χ x)}
    {y : (x : X) → Pool (Fin (n x)) (S.k (χ x)) (m x)}
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i} (l : ∀ i, Series (res i) (T i))
    [∀ i, Algebra (S.k i) (L i)] (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)

structure Meter (E : Env S χ) (d b : ℕ) (q : (x : X) → Family (n x) (prec x) (S.k (χ x)))
    (a : (x : X) → Fin t ≃ A x) (g : X → ℕ) : Prop where
  access : Access E d q
  labels : Numbered E a
  grid : N E g
  enough : ∀ x, d*b < g x
  pos : 1 ≤ d

theorem Meter.comp (h : Meter E d b q a g) (e : From E σ D) :
    Meter D d b (fun y ↦ q (σ y)) (fun y ↦ a (σ y)) (fun y ↦ g (σ y)) :=
  ⟨h.access.comp e,h.labels.comp e,h.grid.comp e,fun _ ↦ h.enough _,h.pos⟩

include hl in
theorem Meter.compare (h : Meter E d b q a g) (hr : Numbered E r) (hr' : Numbered E r')
    (hx : Center E x₁) (hx' : Center E x₂) :
    UCost.B E (fun x ↦
      (standardObserver (L (χ x)) d (A x) b).score (R x) ((l (χ x)).base ∘ x₁ x) (truncated (T (χ x)) (q x))
        ((T (χ x))^prec x) (u (χ x)) ≤
      (standardObserver (L (χ x)) d (A x) b).score (R' x) ((l (χ x)).base ∘ x₂ x) (truncated (T (χ x)) (q x))
        ((T (χ x))^prec x) (u (χ x))) := by
  apply UCost.B.congr _ (fun x ↦ (compare_numeric d b (a x) (r x) (x₁ x) (q x)
    (node (S.H (χ x)) (g x)) (l (χ x)) (hl _) (node_inj (S.H (χ x)) _) h.pos (h.access.degree x)
    (h.enough x) (r' x) (x₂ x)).symm)
  apply ex_digits h.grid
  intro Y σ D e c' hc'
  apply all_digits (h.grid.comp e)
  intro Z τ U f c hc
  exact CP.leVal l
    ((h.access.comp (e.trans f)).basic (h.labels.comp (e.trans f)) (hr.comp (e.trans f))
      (hx.comp (e.trans f)) hc)
    ((h.access.comp (e.trans f)).basic (h.labels.comp (e.trans f)) (hr'.comp (e.trans f))
      (hx'.comp (e.trans f)) (hc'.comp f))

include hl in
theorem Meter.mixed (h : Meter E d b q a g) (hr : Numbered E r)
    (hx : Center E x₁) (hy : Points E y)
    {i : (x : X) → Port t d b ↪ Fin (m x)} (hi : ∀ j, N E (fun x ↦ (i x j).val))
    (F : Finset (Port t d b)) :
    UCost.B E (fun x ↦
      let π := pattern (L (χ x)) d b (m x) (a x) (i x,F)
      Met (standardObserver (L (χ x)) d (A x) b) (R x) ((l (χ x)).base ∘ x₁ x) (truncated (T (χ x)) (q x))
        ((T (χ x))^prec x) (u (χ x)) (liftPool (l (χ x)) (y x)) π.1 π.2) := by
  apply UCost.B.congr _ (fun x ↦ (met_numeric d b (a x) (r x) (x₁ x) (q x)
    (node (S.H (χ x)) (g x)) (l (χ x)) (hl _) (node_inj (S.H (χ x)) _) h.pos (h.access.degree x)
    (h.enough x) (y x) (i x) F).symm)
  apply ex_digits h.grid
  intro Y σ D e c' hc'
  apply all_digits (h.grid.comp e)
  intro Z τ U f c hc
  exact CP.leVal l
    ((h.access.comp (e.trans f)).basic (h.labels.comp (e.trans f)) (hr.comp (e.trans f))
      (hx.comp (e.trans f)) hc)
    ((h.access.comp (e.trans f)).picked (h.labels.comp (e.trans f)) (hr.comp (e.trans f))
      (hx.comp (e.trans f)) (hy.comp (e.trans f)) (f := fun z ↦ i (σ (τ z)))
      (fun j ↦ (hi j).comp (e.trans f)) F (hc'.comp f))

end UValueSearch

end

/-!
# Accessing a bounded set from its membership vector

The controller can dispatch on the cardinality of the support and
enumerate all orders of that support. The result may not depend on the
order. This is enough to evaluate observer scores of any bounded chart.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost WScaling.Change.Search
open scoped Classical

variable {S : Spec} {X Y : Type} {χ : X → S.I}
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)}
    {n : X → ℕ} {t w : ℕ}
    {A R : (x : X) → Finset (Fin (n x))}
    {a : (x : X) → Fin t ≃ A x} {P : X → Prop}

theorem Members.eq (hn : N E n) (hA : Members E A) (hR : Members E R) :
    B E (fun x ↦ A x = R x) := by
  apply B.congr (p := fun x ↦ ∀ i, i ∈ A x ↔ i ∈ R x)
  · exact B.all hn (fun e i hi ↦ (hA e i hi).iff (hR e i hi))
  · exact fun _ ↦ Finset.ext_iff.symm

theorem Members.reduce (hn : N E n) (hA : Members E A)
    (hsize : ∀ x, (A x).card ≤ w)
    (hP : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ (t : ℕ), t ≤ w → ∀ a : (y : Y) → Fin t ≃ A (σ y), Numbered D a →
        B D (fun y ↦ P (σ y))) : B E P := by
  apply B.congr (p := fun x ↦ ∃ t : Fin (w+1), ∃ f : Fin t.val ↪ Fin (n x),
    labels f = A x ∧ P x)
  · apply B.ex_const
    intro t
    apply ex_inj hn
    intro Y σ D e f hf
    have hL : Members D (fun y ↦ labels (f y)) :=
      Numbered.members (a := fun y ↦ enumerated (f y) rfl) hf
    apply B.split (Members.eq (A := fun y ↦ labels (f y)) (R := fun y ↦ A (σ y)) (hn.comp e) hL (hA.comp e))
    · intro Z τ U g he
      apply (hP (e.trans g) t.val (Nat.le_of_lt_succ t.isLt)
        (fun z ↦ enumerated (f (τ z)) (he z)) (fun j ↦ (hf j).comp g)).congr
      exact fun z ↦ (and_iff_right (he z)).symm
    · intro Z τ U g he
      exact (B.const False).congr fun z ↦ ⟨False.elim,fun h ↦ he z h.1⟩
  · intro x
    exact ⟨fun ⟨_,_,_,hp⟩ ↦ hp,fun hp ↦
      ⟨⟨_,Nat.lt_succ_of_le (hsize x)⟩,_,listed (A x).equivFin.symm,hp⟩⟩

theorem cuts_cost {j : Fin (w+1)} {f : (x : X) → Fin j.val → Fin (n x)}
    (h : Digits E f) :
    Members E (fun x ↦ cuts (n := n x) (w := w) ⟨j,f x⟩) := by
  intro Y σ D e i hi
  apply B.congr (p := fun y ↦ ∃ v, (f (σ y) v).val = (i y).val)
  · exact B.ex_const (fun v ↦ ((h v).comp e).eq hi)
  · intro y
    simp [cuts,Fin.ext_iff]

variable {P' : (x : X) → Slots (n x) w → Prop}

theorem all_slots (hn : N E n)
    (hp : ∀ j : Fin (w+1), ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ f : (y : Y) → Fin j.val → Fin (n (σ y)), Digits D f →
        B D (fun y ↦ P' (σ y) ⟨j,f y⟩)) :
    B E (fun x ↦ ∀ i, P' x i) := by
  apply B.congr (p := fun x ↦ ∀ j f, P' x ⟨j,f⟩)
  · exact B.all_const (fun j ↦ all_digits hn (hp j))
  · intro x
    exact ⟨fun h i ↦ h _ _,fun h _ _ ↦ h _⟩

end UValueSearch

end

/-!
# Uniform deterministic finite searches

A search can report whether an output is available, and return a
valid output if so. This implements a literal priority order, with
every variable-size choice using the first successful small index.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost
open scoped Classical

variable {S : Spec} {X Y I : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)}
    {r s : (x : X) → Val (S.K (χ x)) → Prop} {n : X → ℕ} {p : X → Prop}

structure Sweep (E : Env S χ) (r : (x : X) → Val (S.K (χ x)) → Prop) : Prop where
  test : B E (fun x ↦ ∃ v, r x v)
  take : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    (∀ y, ∃ v, r (σ y) v) → HasRun D (fun y ↦ r (σ y))

namespace Sweep

theorem congr (h : Sweep E r) (e : ∀ x v, r x v ↔ s x v) : Sweep E s :=
  (show r = s from funext fun x ↦ funext fun v ↦ propext (e x v)) ▸ h

theorem empty : Sweep E (fun _ _ ↦ False) :=
  ⟨(B.const False).congr (fun _ ↦ by simp),fun _ h ↦
    ⟨_,P.lit 0,fun y ↦ (h y).elim (fun _ e ↦ e)⟩⟩

theorem point (h : B E p) {f : (x : X) → Val (S.K (χ x))} (hf : P E f) :
    Sweep E (fun x v ↦ p x ∧ v = f x) :=
  ⟨h.congr (fun _ ↦ by simp),fun e he ↦ ⟨_,hf.comp e,fun y ↦ by
    obtain ⟨_,hy,_⟩ := he y
    exact ⟨hy,rfl⟩⟩⟩

theorem split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D → (∀ y, p (σ y)) →
      Sweep D (fun y ↦ r (σ y)))
    (b : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D → (∀ y, ¬p (σ y)) →
      Sweep D (fun y ↦ r (σ y))) : Sweep E r := by
  refine ⟨B.split h (fun e a ↦ (l e a).test) (fun e a ↦ (b e a).test),?_⟩
  intro Y σ D e he
  exact HasRun.split (h.comp e)
    (fun f a ↦ (l (e.trans f) a).take (.refl _) (fun _ ↦ he _))
    (fun f a ↦ (b (e.trans f) a).take (.refl _) (fun _ ↦ he _))

theorem or (h : Sweep E r) (j : Sweep E s) : Sweep E (fun x v ↦ r x v ∨ s x v) := by
  refine ⟨(h.test.or j.test).congr (fun _ ↦ exists_or.symm),?_⟩
  intro Y σ D e he
  apply HasRun.split (h.test.comp e)
  · intro Z τ U f ht
    exact (h.take (e.trans f) ht).mono (fun _ _ ↦ Or.inl)
  · intro Z τ U f ht
    apply (j.take (e.trans f) ?_).mono (fun _ _ ↦ Or.inr)
    intro z
    exact (exists_or.mp (he (τ z))).resolve_left (ht z)

theorem fixed {R : (x : X) → I → Val (S.K (χ x)) → Prop} [Fintype I] (h : ∀ i, Sweep E (fun x ↦ R x i)) :
    Sweep E (fun x v ↦ ∃ i, R x i v) := by
  have h' (S : Finset I) : Sweep E (fun x v ↦ ∃ i ∈ S, R x i v) := by
    induction S using Finset.induction_on with
    | empty => exact empty.congr (fun _ _ ↦ by simp)
    | insert a S _ ih => exact ((h a).or ih).congr fun _ _ ↦ by simp
  exact (h' Finset.univ).congr fun _ _ ↦ by simp

theorem index {R : (x : X) → Fin (n x) → Val (S.K (χ x)) → Prop} (hn : N E n)
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y ↦ (i y).val) →
      Sweep D (fun y ↦ R (σ y) (i y))) :
    Sweep E (fun x v ↦ ∃ i, R x i v) := by
  refine ⟨(B.ex hn (p := fun x i ↦ ∃ v, R x i v) (fun e i hi ↦ (h e i hi).test)).congr
    (fun _ ↦ exists_comm),?_⟩
  intro Y σ D e he
  obtain ⟨i,hi,hy⟩ := N.select (hn.comp e)
    (p := fun y i ↦ ∃ v, R (σ y) i v)
    (fun f i hi ↦ (h (e.trans f) i hi).test) (fun y ↦ exists_comm.mp (he y))
  exact ((h e i hi).take (.refl _) hy).mono (fun y _ hv ↦ ⟨i y,hv⟩)

theorem tuple {t : ℕ} {R : (x : X) → (Fin t → Fin (n x)) → Val (S.K (χ x)) → Prop} (hn : N E n)
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin t → Fin (n (σ y)), Digits D i → Sweep D (fun y ↦ R (σ y) (i y))) :
    Sweep E (fun x v ↦ ∃ i, R x i v) := by
  refine ⟨(B.ex_tuple hn (q := fun x i ↦ ∃ v, R x i v)
    (fun e i hi ↦ (h e i hi).test)).congr (fun _ ↦ exists_comm),?_⟩
  intro Y σ D e he
  obtain ⟨i,hi,hy⟩ := N.select_tuple (hn.comp e)
    (q := fun y i ↦ ∃ v, R (σ y) i v)
    (fun f i hi ↦ (h (e.trans f) i hi).test) (fun y ↦ exists_comm.mp (he y))
  exact ((h e i hi).take (.refl _) hy).mono (fun y _ hv ↦ ⟨i y,hv⟩)

end Sweep
end UValueSearch

end

/-!
# Score comparison with varying supports

This file permits every observer to have its own support size, and
every reference set to have its own size below the uniform width.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {S : Spec} {X Y : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)}
    {n prec g m : X → ℕ} {d width limit b : ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {A R R' : (x : X) → Finset (Fin (n x))}
    {x₁ x₂ : (x : X) → Fin (n x) → S.k (χ x)}
    {y y' : (x : X) → Pool (Fin (n x)) (S.k (χ x)) (m x)}
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i} (l : ∀ i, Series (res i) (T i))
    [∀ i, Algebra (S.k i) (L i)] (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)

structure SparseSet (E : Env S χ) (width : ℕ)
    (R : (x : X) → Finset (Fin (n x))) : Prop where
  read : Members E R
  size : ∀ x, (R x).card ≤ width

omit [Work S] in
theorem SparseSet.comp (h : SparseSet E width R) (e : From E σ D) :
    SparseSet D width (fun y ↦ R (σ y)) := ⟨Members.comp h.read e,fun _ ↦ h.size _⟩

omit [Work S] in
theorem SparseSet.reduce (h : SparseSet E width R) (hn : N E n)
    {P : X → Prop}
    (hP : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ (t : ℕ), t ≤ width → ∀ a : (y : Y) → Fin t ≃ R (σ y), Numbered D a →
        B D (fun y ↦ P (σ y))) : B E P :=
  Members.reduce (A := R) hn h.read h.size hP

structure Measure (E : Env S χ) (d : ℕ) (q : (x : X) → Family (n x) (prec x) (S.k (χ x)))
    (g : X → ℕ) : Prop where
  access : Access E d q
  grid : N E g
  labels : N E n
  pos : 1 ≤ d

theorem Measure.comp (h : Measure E d q g) (e : From E σ D) :
    Measure D d (fun y ↦ q (σ y)) (fun y ↦ g (σ y)) :=
  ⟨h.access.comp e,h.grid.comp e,h.labels.comp e,h.pos⟩

include hl in
theorem Measure.compare (h : Measure E d q g) (degree : ℕ → ℕ)
    (hA : SparseSet E limit A) (hsize : ∀ x, d * degree (A x).card < g x)
    (hR : SparseSet E width R) (hR' : SparseSet E width R')
    (hx : Center E x₁) (hx' : Center E x₂) :
    B E (fun x ↦
      (standardObserver (L (χ x)) d (A x) (degree (A x).card)).score
        (R x) ((l (χ x)).base ∘ x₁ x) (truncated (T (χ x)) (q x)) ((T (χ x))^prec x) (u (χ x)) ≤
      (standardObserver (L (χ x)) d (A x) (degree (A x).card)).score
        (R' x) ((l (χ x)).base ∘ x₂ x) (truncated (T (χ x)) (q x)) ((T (χ x))^prec x) (u (χ x))) := by
  apply hR.reduce h.labels
  intro Y σ D e w _ r hr
  apply (hR'.comp e).reduce (h.labels.comp e)
  intro Z τ U f w' _ r' hr'
  apply (hA.comp (e.trans f)).reduce (h.labels.comp (e.trans f))
  intro W ρ V k t _ a ha
  let γ := (e.trans f).trans k
  have hc (z : W) := numbered_card (a z)
  have meter : Meter V d (degree t) (fun z ↦ q (σ (τ (ρ z)))) a
      (fun z ↦ g (σ (τ (ρ z)))) :=
    ⟨h.access.comp γ,ha,h.grid.comp γ,fun z ↦ by rw [← hc z]; exact hsize _,h.pos⟩
  simp only [hc]
  exact meter.compare l hl (hr.comp (f.trans k)) (hr'.comp k)
    (hx.comp γ) (hx'.comp γ)

include hl in
theorem Measure.preserves (h : Measure E d q g) (hm : N E m)
    (hA : SparseSet E limit A) (hsize : ∀ x, d*b < g x)
    (hR : SparseSet E width R) (hx : Center E x₁)
    (hy : Points E y) (hy' : Points E y') :
    B E (fun x ↦ ∀ p : Mask (standardObserver (L (χ x)) d (A x) b) (m x),
      Met (standardObserver (L (χ x)) d (A x) b) (R x) ((l (χ x)).base ∘ x₁ x) (truncated (T (χ x)) (q x))
        ((T (χ x))^prec x) (u (χ x)) (liftPool (l (χ x)) (y x)) p.1 p.2 →
      Met (standardObserver (L (χ x)) d (A x) b) (R x) ((l (χ x)).base ∘ x₁ x) (truncated (T (χ x)) (q x))
        ((T (χ x))^prec x) (u (χ x)) (liftPool (l (χ x)) (y' x)) p.1 p.2) := by
  apply hA.reduce h.labels
  intro Y σ D e t _ a ha
  have meter : Meter D d b (fun z ↦ q (σ z)) a (fun z ↦ g (σ z)) :=
    ⟨h.access.comp e,ha,h.grid.comp e,fun _ ↦ hsize _,h.pos⟩
  apply (hR.comp e).reduce (h.labels.comp e)
  intro Z τ U f w _ r hr
  apply all_masks (L := L) (fun z ↦ a (τ z)) (hm.comp (e.trans f))
  intro W ρ V k i hi F
  let γ := (e.trans f).trans k
  have hm' := meter.comp (f.trans k)
  exact (hm'.mixed l hl (hr.comp k) (hx.comp γ) (hy.comp γ) (i := i) hi F).imp
    (hm'.mixed l hl (hr.comp k) (hx.comp γ) (hy'.comp γ) (i := i) hi F)

end UValueSearch

end

/-!
# Runtime enumeration of all trial parameters

Supports are obtained from bounded tuples of distinct labels. Assignments
are generated once by iterating the same number of residue grid indices.
A noninjective tuple can be rejected without reading the candidate.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch.Sweep

open ValueSearch UCost WScaling.Change.Search
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n g : X → ℕ} {w t : ℕ}

theorem inj {Q : (x : X) → (Fin t ↪ Fin (n x)) → Val (S.K (χ x)) → Prop}
    (hn : N E n)
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin t ↪ Fin (n (σ y)), (∀ j, N D (fun y ↦ (i y j).val)) →
        Sweep D (fun y ↦ Q (σ y) (i y))) :
    Sweep E (fun x v ↦ ∃ i, Q x i v) := by
  apply Sweep.congr (r := fun x v ↦ ∃ i : Fin t → Fin (n x),
    ∃ h : Function.Injective i, Q x ⟨i,h⟩ v)
  · apply Sweep.tuple hn
    intro Y σ D e i hi
    apply Sweep.split hi.inj
    · intro Z τ U f he
      apply (h (e.trans f) (fun z ↦ ⟨i (τ z),he z⟩) (hi.comp f)).congr
      exact fun z _ ↦ ⟨fun g ↦ ⟨he z,g⟩,fun ⟨_,g⟩ ↦ g⟩
    · intro Z τ U f he
      exact Sweep.empty.congr fun z _ ↦ ⟨False.elim,fun ⟨g,_⟩ ↦ he z g⟩
  · exact fun _ _ ↦ ⟨fun ⟨i,hi,g⟩ ↦ ⟨⟨i,hi⟩,g⟩,fun ⟨i,g⟩ ↦ ⟨i,i.injective,g⟩⟩

theorem bounded {Q : (x : X) → Finset (Fin (n x)) → Val (S.K (χ x)) → Prop}
    (hn : N E n)
    (h : ∀ t : ℕ, t ≤ w → ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ R : (y : Y) → Finset (Fin (n (σ y))), ∀ a : (y : Y) → Fin t ≃ R y,
        Numbered D a → Sweep D (fun y ↦ Q (σ y) (R y))) :
    Sweep E (fun x v ↦ ∃ R, R.card ≤ w ∧ Q x R v) := by
  apply Sweep.congr (r := fun x v ↦ ∃ j : Fin (w+1), ∃ i : Fin j.val ↪ Fin (n x),
    Q x (labels i) v)
  · apply Sweep.fixed
    intro j
    apply Sweep.inj hn
    intro Y σ D e i hi
    exact h j.val (Nat.le_of_lt_succ j.isLt) e _ (fun y ↦ enumerated (i y) rfl) hi
  · intro x v
    constructor
    · rintro ⟨j,i,h⟩
      exact ⟨_,by rw [card_labels]; exact Nat.le_of_lt_succ j.isLt,h⟩
    · rintro ⟨R,hR,h⟩
      refine ⟨⟨R.card,Nat.lt_succ_of_le hR⟩,listing R.equivFin.symm,?_⟩
      rwa [listed]

theorem slots {Q : (x : X) → Slots (n x) w → Val (S.K (χ x)) → Prop}
    (hn : N E n)
    (h : ∀ j : Fin (w+1), ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin j.val → Fin (n (σ y)), Digits D i →
        Sweep D (fun y ↦ Q (σ y) ⟨j,i y⟩)) :
    Sweep E (fun x v ↦ ∃ i, Q x i v) := by
  apply Sweep.congr (r := fun x v ↦ ∃ j i, Q x ⟨j,i⟩ v)
  · exact Sweep.fixed (fun j ↦ Sweep.tuple hn (h j))
  · exact fun _ _ ↦ ⟨fun ⟨j,i,g⟩ ↦ ⟨⟨j,i⟩,g⟩,fun ⟨⟨j,i⟩,g⟩ ↦ ⟨j,i,g⟩⟩

theorem optional {Q : (x : X) → Option (Fin (n x)) → Val (S.K (χ x)) → Prop}
    (hn : N E n) (h₀ : Sweep E (fun x ↦ Q x none))
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y ↦ (i y).val) →
        Sweep D (fun y ↦ Q (σ y) (some (i y)))) :
    Sweep E (fun x v ↦ ∃ i, Q x i v) := by
  apply (h₀.or (Sweep.index hn (R := fun x i ↦ Q x (some i)) h)).congr
  intro x v
  constructor
  · rintro (h | ⟨j,h⟩)
    · exact ⟨none,h⟩
    · exact ⟨some j,h⟩
  · rintro ⟨(_ | j),h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,h⟩

variable [Work S] {A : (x : X) → Finset (Fin (n x))}

theorem assignment {Q : (x : X) → (A x → S.k (χ x)) → Val (S.K (χ x)) → Prop}
    (hg : N E g) (a : (x : X) → Fin t ≃ A x)
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin t → Fin (g (σ y)), Digits D i →
        Sweep D (fun y ↦ Q (σ y) (node (S.H (χ (σ y))) (g (σ y)) ∘ i y ∘ (a (σ y)).symm))) :
    Sweep E (fun x v ↦ ∃ i, (∀ j, i j ∈ gridSet (S.H (χ x)) (g x)) ∧ Q x i v) := by
  apply (Sweep.tuple hg (R := fun x i ↦ Q x (node (S.H (χ x)) (g x) ∘ i ∘ (a x).symm)) h).congr
  intro x v
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,fun j ↦ Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,h⟩
  · rintro ⟨i,hi,h⟩
    have ht (j : Fin t) : ∃ z, node (S.H (χ x)) (g x) z = i (a x j) := by
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp (hi (a x j))
      exact ⟨z,hz⟩
    choose z hz using ht
    refine ⟨z,?_⟩
    have he : node (S.H (χ x)) (g x) ∘ z ∘ (a x).symm = i := by
      funext j
      simp [hz]
    rwa [he]

end UValueSearch.Sweep

end
