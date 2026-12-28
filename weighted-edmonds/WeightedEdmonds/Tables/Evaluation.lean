import WeightedEdmonds.Model.Iteration
import WeightedEdmonds.Tables.Interpolation

/-! Finite control flow for the constant-dimensional inverse step. -/
noncomputable section
namespace UCost.Sparse
variable {Ω : Spec} {X I : Type} {χ : X → Ω.I} {E : Env Ω χ}
  {f : (x : X) → Val (Ω.K (χ x))} {p : I → X → Prop}

theorem fixed_cases [Fintype I]
    (test : ∀ i, B E (p i))
    (cover : ∀ x, ∃ i, p i x)
    (branch : ∀ i, ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)}, From E σ D →
      (∀ y, p i (σ y)) → P D (fun y => f (σ y))) : P E f := by
  classical
  suffices h : ∀ S : Finset I, ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)},
      From E σ D → (∀ y, ∃ i ∈ S, p i (σ y)) → P D (fun y => f (σ y)) by
    apply h Finset.univ (From.refl E)
    intro x
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,Finset.mem_univ _,hi⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Y σ D _ h
    apply (P.lit 0).congr
    intro y
    obtain ⟨i,hi,_⟩ := h y
    exact False.elim (Finset.notMem_empty i hi)
  | @insert i S _ ih =>
    intro Y σ D e h
    apply P.split ((test i).comp e)
    · intro Z τ U g hg
      exact branch i (e.trans g) hg
    · intro Z τ U g hg
      apply ih (e.trans g)
      intro z
      obtain ⟨j,hj,hp⟩ := h (τ z)
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun he =>
        hg z (he ▸ hp)),hp⟩

end UCost.Sparse

end

/-!
Indices of additive terms in a local row. The three fixed alternatives
are the constant slice, a table cell, and an independent noise term.
The static external degree never requires a variable-size code table.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.LocalEval

variable {Ω : Spec} {X Y σ : Type} {χ : X → Ω.I} {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {p u v : X → ℕ} {d : ℕ}

def Ticket (E : Env Ω χ) (t : (x : X) → Terms (p x) d) : Prop :=
  (∃ i : (x : X) → Fin (p x), N E (fun x => (i x).val) ∧
    ∀ x, t x = .inl (.inl (i x))) ∨
  (∃ (i : (x : X) → Fin (p x)) (j : Fin d), N E (fun x => (i x).val) ∧
    ∀ x, t x = .inl (.inr (i x,j))) ∨
  (∀ x, t x = .inr ())

theorem Ticket.comp {t : (x : X) → Terms (p x) d}
    (h : Ticket E t) (e : From E φ D) : Ticket D (fun y => t (φ y)) := by
  rcases h with ⟨i,hi,h⟩ | ⟨i,j,hi,h⟩ | h
  · exact .inl ⟨_,hi.comp e,fun y => h (φ y)⟩
  · exact .inr (.inl ⟨_,j,hi.comp e,fun y => h (φ y)⟩)
  · exact .inr (.inr fun y => h (φ y))

structure KeyAt (E : Env Ω χ) (c : X → Key σ) : Prop where
  t : N E (fun x => (c x).1)
  z : N E (fun x => (c x).2.1)
  u : ∀ a, N E (fun x => (c x).2.2 a)

theorem KeyAt.add {a b : X → Key σ} (ha : KeyAt E a) (hb : KeyAt E b) :
    KeyAt E (fun x => a x + b x) :=
  ⟨ha.t.add hb.t,ha.z.add hb.z,fun j => (ha.u j).add (hb.u j)⟩

theorem KeyAt.sum {I : Type} (S : Finset I) {a : X → I → Key σ}
    (h : ∀ i, KeyAt E (fun x => a x i)) :
    KeyAt E (fun x => ∑ i ∈ S, a x i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.const 0,.const 0,fun _ => .const 0⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Ticket.keyAt {t : (x : X) → Terms (p x) d} (ht : Ticket E t)
    (hp : N E p) (hu : N E u) (hv : N E v) (a : σ) :
    KeyAt E (fun x => key (u x) (v x) a (t x)) := by
  rcases ht with ⟨i,hi,h⟩ | ⟨i,j,hi,h⟩ | h
  · simp only [h,key]
    exact ⟨hu.mul hi,.const 0,fun _ => .const 0⟩
  · simp only [h,key,ord,deg]
    exact ⟨(hi.mul hu).add (hv.mul (.const _)),.const _,fun _ => .const 0⟩
  · simp only [h,key]
    exact ⟨hu.mul hp,.const 0,fun b => N.const (Finsupp.single a 1 b)⟩

theorem monKeyAt [DecidableEq σ] [Fintype σ] (m : σ →₀ ℕ)
    {q : (x : X) → Slot m → Terms (p x) d}
    (hq : ∀ i, Ticket E (fun x => q x i)) (hp : N E p) (hu : N E u) (hv : N E v) :
    KeyAt E (fun x => monKey (key (u x) (v x)) (q x)) :=
  KeyAt.sum Finset.univ fun i => (hq i).keyAt hp hu hv i.1

end UCost.Local

end

/-!
A monomial has a fixed number of slots. Summation over their term choices
is implemented by a fixed nesting of counted scalar loops.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.LocalEval
variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {p : X → ℕ} {d : ℕ}

theorem sumTerms (hp : N E p) {f : (x : X) → Terms (p x) d → Ω.k (χ x)}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ t : (y : Y) → Terms (p (φ y)) d, Ticket D t →
      F D (fun y => f (φ y) (t y))) :
    F E (fun x => ∑ i, f x i) := by
  simp only [Terms,Fintype.sum_sum_type, Fintype.sum_unique, Pos,Fintype.sum_prod_type]
  apply F.add
  · apply F.add
    · apply F.sum hp
      intro Y φ D e i hi
      exact h e (fun y => .inl (.inl (i y))) (.inl ⟨i,hi,fun _ => rfl⟩)
    · apply F.sum hp
      intro Y φ D e i hi
      apply F.sum_const
      intro j
      exact h e (fun y => .inl (.inr (i y,j))) (.inr (.inl ⟨i,j,hi,fun _ => rfl⟩))
  · exact h (From.refl E) (fun _ => .inr ()) (.inr (.inr (fun _ => rfl)))

theorem sumFinSlots {r : ℕ} (hp : N E p)
    {f : (x : X) → (Fin r → Terms (p x) d) → Ω.k (χ x)}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ t : (y : Y) → Fin r → Terms (p (φ y)) d,
      (∀ i, Ticket D (fun y => t y i)) →
      F D (fun y => f (φ y) (t y))) :
    F E (fun x => ∑ i, f x i) := by
  induction r generalizing X with
  | zero =>
    simp only [Fintype.sum_unique]
    exact (h (From.refl E) (fun _ => Fin.elim0) fun i => Fin.elim0 i).congr fun x =>
      congrArg (f x) (Subsingleton.elim _ _)
  | succ r ih =>
    have hh (x : X) :
        (∑ i, f x i) = ∑ t, ∑ q, f x (Fin.cons t q) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r+1) => Terms (p x) d))
        _ _ (fun _ => rfl)).symm
    simp only [hh]
    apply sumTerms hp
    intro Y φ D e t ht
    apply ih (hp.comp e)
    intro Z τ U g q hq
    apply h (e.trans g) (fun z => Fin.cons (t (τ z)) (q z))
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using ht.comp g
    | succ j => simpa only [Fin.cons_succ] using hq j

theorem sumSlots {I : Type} [Fintype I] [DecidableEq I] (hp : N E p)
    {f : (x : X) → (I → Terms (p x) d) → Ω.k (χ x)}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ t : (y : Y) → I → Terms (p (φ y)) d,
      (∀ i, Ticket D (fun y => t y i)) →
      F D (fun y => f (φ y) (t y))) :
    F E (fun x => ∑ i, f x i) := by
  let e := Fintype.equivFin I
  have he (x : X) : (∑ i, f x i) =
      ∑ i : Fin (Fintype.card I) → Terms (p x) d, f x (i ∘ e) :=
    (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Terms (p x) d)))
      _ _ (fun _ => rfl)).symm
  simp only [he]
  apply sumFinSlots hp
  intro Y φ D g t ht
  exact h g _ fun i => ht (e i)

end UCost.Local

end

/-!
Constant-size matrices. Permutations are unrolled once in a fixed
program, and every operation is a charged scalar operation.
-/

noncomputable section
namespace UCost.Local
open scoped Matrix

variable {Ω : Spec} {X I : Type} {χ : X → Ω.I} [Work Ω] {E : Env Ω χ}

theorem addFixed (S : Finset I) {f : (x : X) → I → Ω.k (χ x)}
    (h : ∀ i, F E (fun x => f x i)) :
    F E (fun x => ∑ i ∈ S, f x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (F.zero (E := E))
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem mulFixed (S : Finset I) {f : (x : X) → I → Ω.k (χ x)}
    (h : ∀ i, F E (fun x => f x i)) :
    F E (fun x => ∏ i ∈ S, f x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (F.one (E := E))
  | @insert i S hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem signFixed (a : ℤˣ) : F E (fun x => ((a : ℤ) : Ω.k (χ x))) := by
  rcases Int.units_eq_one_or a with rfl|rfl
  · simpa using (F.one (E := E))
  · simpa using (F.one (E := E)).neg

variable [Fintype I] [DecidableEq I] {A : (x : X) → Matrix I I (Ω.k (χ x))}

theorem detFixed (h : ∀ i j, F E (fun x => A x i j)) :
    F E (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  apply addFixed
  intro π
  exact (signFixed _).mul (mulFixed Finset.univ fun i => h (π i) i)

theorem inverseFixed (h : ∀ i j, F E (fun x => A x i j)) (i j : I) :
    F E (fun x => (A x)⁻¹ i j) := by
  simp only [Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_apply,smul_eq_mul,
    Ring.inverse_eq_inv]
  apply (detFixed h).inv.mul
  apply detFixed
  intro u v
  by_cases hu : u = j
  · subst u
    by_cases hv : v = i
    · subst v
      simpa using (F.one (E := E))
    · simpa [hv] using (F.zero (E := E))
  · simpa [hu] using h u v

theorem solveFixed (h : ∀ i j, F E (fun x => A x i j))
    {b : (x : X) → I → Ω.k (χ x)} (hb : ∀ i, F E (fun x => b x i)) (i : I) :
    F E (fun x => ((A x)⁻¹ *ᵥ b x) i) := by
  simp only [Matrix.mulVec,dotProduct]
  exact addFixed Finset.univ fun j => (inverseFixed h i j).mul (hb j)

end UCost.Local

end

/-!
Uniform scalar evaluation of every noisy coefficient. The local test
is fixed and its coefficients must be computable in the working field.
The scalar inputs may vary with all the dimensions and query values.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.LocalEval
variable {Ω : Spec} {X Y σ ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {p : X → ℕ} {d : ℕ}

structure Center (E : Env Ω χ) (S : (x : X) → Slice (p x) σ (Ω.k (χ x))) : Prop where
  read : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
    ∀ i : (y : Y) → Fin (p (φ y)), N D (fun y => (i y).val) →
    ∀ a, F D (fun y => S (φ y) (i y) a)

structure Cells (E : Env Ω χ) (V : (x : X) → Table (p x) d (σ → Ω.k (χ x))) : Prop where
  read : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
    ∀ i : (y : Y) → Fin (p (φ y)), N D (fun y => (i y).val) →
    ∀ j a, F D (fun y => V (φ y) (i y,j) a)

structure Law (E : Env Ω χ) (f : (v : Ω.I) → Test σ (Ω.k v)) : Prop where
  stable : ∃ A, ∀ v, (f v).support = A
  read : ∀ m, F E (fun x => MvPolynomial.coeff m (f (χ x)))

variable {S : (x : X) → Slice (p x) σ (Ω.k (χ x))} {V : (x : X) → Table (p x) d (σ → Ω.k (χ x))}
  {f : (v : Ω.I) → Test σ (Ω.k v)}

theorem Center.comp (hs : Center E S) (e : From E φ D) :
    Center D (fun y => S (φ y)) := ⟨fun g => hs.read (e.trans g)⟩

theorem Cells.comp (hv : Cells E V) (e : From E φ D) :
    Cells D (fun y => V (φ y)) := ⟨fun g => hv.read (e.trans g)⟩

theorem Law.comp (hf : Law E f) (e : From E φ D) :
    Law D f := ⟨hf.stable,fun m => (hf.read m).comp e⟩

theorem Ticket.atom {t : (x : X) → Terms (p x) d}
    (ht : Ticket E t) (hs : Center E S) (hv : Cells E V) (a : σ) :
    F E (fun x => data (S x) (V x) a (t x)) := by
  rcases ht with ⟨i,hi,h⟩ | ⟨i,j,hi,h⟩ | h
  · simp only [h,data]
    exact hs.read (From.refl E) i hi a
  · simp only [h,data]
    exact hv.read (From.refl E) i hi j a
  · simp only [h,data]
    exact F.one

variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] [Work Ω] in
theorem KeyAt.eq {a b : X → Key σ} (ha : KeyAt E a) (hb : KeyAt E b) :
    B E (fun x => a x = b x) := by
  have hc : B E (fun x => ∀ i, (a x).2.2 i = (b x).2.2 i) :=
    B.all_const fun i => (ha.u i).eq (hb.u i)
  apply ((ha.t.eq hb.t).and ((ha.z.eq hb.z).and hc)).congr
  intro x
  exact ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 (Finsupp.ext h.2.2)),
    fun h => by rw [h]; simp⟩

theorem valueCost (hp : N E p) (hs : Center E S) (hv : Cells E V) (hf : Law E f)
    {u v a b : X → ℕ} (hu : N E u) (hw : N E v) (ha : N E a) (hb : N E b) (m : σ →₀ ℕ) :
    F E (fun x => value (u x) (v x) (S x) (V x) (f (χ x)) (a x) (b x) m) := by
  obtain ⟨A,hA⟩ := hf.stable
  simp only [value,scalarRow,hA]
  apply F.sum_finset
  intro r _
  apply sumSlots hp
  intro Y φ D e t ht
  have ha' : KeyAt D (fun y => (a (φ y),b (φ y),m)) :=
    ⟨ha.comp e,hb.comp e,fun j => .const (m j)⟩
  have hk := monKeyAt r ht (hp.comp e) (hu.comp e) (hw.comp e)
  apply F.branch (ha'.eq hk) _ F.zero
  unfold monVal
  apply ((hf.read r).comp e).mul
  apply F.prod_const
  intro i
  exact (ht i).atom (hs.comp e) (hv.comp e) i.1

theorem centerCost (hp : N E p) (hs : Center E S) (hf : Law E f)
    {a : X → ℕ} (ha : N E a) (m : σ →₀ ℕ) :
    F E (fun x => center (S x) (f (χ x)) (a x) m) := by
  have hz : Cells E (fun x => (0 : Table (p x) 0 (σ → Ω.k (χ x)))) :=
    ⟨fun _ _ _ _ _ => F.zero⟩
  exact valueCost hp hs hz hf (.const 1) (.const 0) ha (.const 0) m

theorem rightCost (hp : N E p) (hs : Center E S) (hv : Cells E V) (hf : Law E f)
    {a : X → ℕ} (ha : N E a) {i : (x : X) → Fin (p x)} (hi : N E (fun x => (i x).val))
    (j : Fin d) (m : σ →₀ ℕ) :
    F E (fun x => right (S x) (V x) (i x,j) (f (χ x)) (a x) m) :=
  valueCost hp hs hv hf (.const (j.val+1)) (hp.sub hi)
    ((N.const (j.val+1)).mul ha) (.const (j.val+1)) m

end UCost.Local

end

/-!
Reading group orders by charged first-success searches, and checking
nonsingularity over a fixed finite set of possible response minors.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.LocalEval
variable {Ω : Spec} {X Y σ ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {p b : X → ℕ} {d ℓ : ℕ}

theorem firstList (n : ℕ) (h : ℕ → Bool) :
    first n (fun i => h i.val = true) = ((List.range n).find? h).getD n := by
  let q (i : Fin n) := h i.val = true
  have hl := first_le n q
  by_cases hh : first n q < n
  · have hp : h (first n q) = true := first_ok hh
    have he : ∀ i, i < first n q → h i ≠ true := by
      intro i hi ht
      exact (not_le_of_gt hi) (first_min (p := q) ⟨i,hi.trans hh⟩ ht)
    have hn : n = (n-1)+1 := by omega
    have hm := first_true (b := n-1) (by omega) hp he
    rw [← hn] at hm
    rw [hm]
    rfl
  · have hz : (List.range n).find? h = none := by
      apply List.find?_eq_none.mpr
      intro i hi ht
      have hi' := List.mem_range.mp hi
      exact hh ((first_min (p := q) ⟨i,hi'⟩ ht).trans_lt hi')
    rw [hz]
    exact Nat.le_antisymm hl (Nat.le_of_not_gt hh)

variable [Fintype σ]

structure Rules (E : Env Ω χ) (f : (v : Ω.I) → ι → Test σ (Ω.k v)) (ℓ : ℕ) : Prop where
  law : ∀ i, Law E (fun v => f v i)
  degree : ∀ v i, ∀ m ∈ (f v i).support, mass m ≤ ℓ

variable {S : (x : X) → Slice (p x) σ (Ω.k (χ x))} {f : (v : Ω.I) → ι → Test σ (Ω.k v)} {e : X → ι → ℕ}

theorem Rules.comp (h : Rules E f ℓ) (g : From E φ D) : Rules D f ℓ :=
  ⟨fun i => (h.law i).comp g,h.degree⟩

variable [DecidableEq σ] {known : σ → Prop} [DecidablePred known]

omit [DecidablePred known] in
theorem jacCost (hp : N E p) (hs : Center E S) (hf : ∀ i, Law E (fun v => f v i))
    (he : ∀ i, N E (fun x => e x i)) (q : Choice known ι ℓ) (i j : Missing known) :
    F E (fun x => jac (S x) (f (χ x)) (e x) q i j) :=
  (F.const (me q i j.val + 1)).mul
    (centerCost hp hs (hf _) (he _) (Finsupp.single j.val 1 + me q i))

theorem eligibleCost (hp : N E p) (hs : Center E S) (hf : ∀ i, Law E (fun v => f v i))
    (he : ∀ i, N E (fun x => e x i)) (q : Choice known ι ℓ) :
    B E (fun x => (jac (S x) (f (χ x)) (e x) q).det ≠ 0) :=
  (detFixed (jacCost hp hs hf he q)).ne F.zero

variable [Fintype ι] [DecidableEq ι]

theorem goodCost (known : σ → Prop) [DecidablePred known]
    (hp : N E p) (hs : Center E S) (hf : Rules E f ℓ)
    (he : ∀ i, N E (fun x => e x i)) :
    B E (fun x => Good known (knownReduced (S x) (f (χ x)) (e x))) := by
  simp only [← passes_iff (hf.degree _),Passes]
  exact B.ex_const (eligibleCost hp hs hf.law he)

variable [∀ v, DecidableEq (Ω.k v)]

omit [DecidableEq ι] in
theorem orderCost (hp : N E p) (hs : Center E S) (hf : Rules E f ℓ)
    (peers : ι → List ι) (hb : N E b) (i : ι) :
    N E (fun x => readOrder (S x) (f (χ x)) peers (b x) i) := by
  simp only [readOrder,← firstList]
  apply N.first (hb.add (.const 1))
  intro Y φ D g t ht
  simp only [occupied,List.any_eq_true,decide_eq_true_eq]
  apply B.ex_const
  intro j
  apply (B.const (j ∈ peers i)).and
  simp only [center_nonzero (hf.degree _ j)]
  apply B.ex_const
  intro m
  exact (centerCost (hp.comp g) (hs.comp g) ((hf.law j).comp g) ht _).ne F.zero

end UCost.Local

end
