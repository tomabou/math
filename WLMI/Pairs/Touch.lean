import WLMI.Pairs.Filtration
import WLMI.Random.Shared

/-!
# Quotient by one generic vector per pair outside a subproblem

To test a minor of the quotient, complete its ordered columns with pure
columns and then mix one external pair at a time. Each step can lose a
possible completion on at most one value of that coordinate.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ S : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

abbrev Color (ι : Type) := ι × Bool
abbrev Choice (ι : Type) := ι → Bool
abbrev Rep (K ι : Type) := Matrix ι (Color ι) K
abbrev Rule (ι : Type) := Law ι (Color ι)
abbrev Tuple (ι : Type) := ι → Color ι
abbrev Paint (ι : Type) := Color ι → ℝ

def pick (a : Choice ι) : Tuple ι := fun i => (i,a i)
def inner (e : Color ι) : Color (ι ⊕ κ) := (.inl e.1,e.2)
def outer (e : Color κ) : Color (ι ⊕ κ) := (.inr e.1,e.2)
def join (f : Tuple ι) (a : Choice κ) : Tuple (ι ⊕ κ) :=
  Sum.elim (inner ∘ f) (outer ∘ pick a)
def project (P : Rule (ι ⊕ κ)) : Rule ι := fun f => ∃ a, P (join f a)

variable {A : Rep K (ι ⊕ κ)} {f : Tuple ι} {x y : κ → K} {a : Choice κ} {s : Finset κ}

def outCol (A : Rep K (ι ⊕ κ)) (j : κ) (b : Bool) :=
  A.col (outer (j,b))
def mixed (A : Rep K (ι ⊕ κ)) (x : κ → K) (j : κ) :=
  outCol A j false + x j • outCol A j true
def assemble (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K)
    (s : Finset κ) (a : Choice κ) : Matrix (ι ⊕ κ) (ι ⊕ κ) K :=
  Matrix.of fun i => Sum.elim (fun j => A i (inner (f j))) (fun j =>
    if j ∈ s then mixed A x j i else outCol A j (a j) i)
def stage (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) (s : Finset κ) :=
  ∃ a, (assemble A f x s a).det ≠ 0
def box (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) :=
  assemble A f x univ (fun _ => false)

theorem start (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) :
    stage A f x ∅ ↔ project (law A) f := by
  unfold stage project law num
  apply exists_congr
  intro a
  have he : assemble A f x ∅ a = cols A (join f a) := by
    ext i j
    cases j <;> simp [assemble,join,inner,outer,pick,outCol]
  rw [he]

theorem complete (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) :
    stage A f x univ ↔ (box A f x).det ≠ 0 := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨a,ha⟩
  have he : assemble A f x univ a = box A f x := by
    ext i j
    cases j <;> simp [box,assemble]
  rwa [← he]

theorem insert_det (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) {j : κ}
    (hj : j ∉ s) (a : Choice κ) :
    (assemble A f x (insert j s) a).det =
      (assemble A f x s (update a j false)).det +
      x j * (assemble A f x s (update a j true)).det := by
  let B := assemble A f x s a
  have hp (b : Bool) : assemble A f x s (update a j b) =
      B.updateCol (.inr j) (outCol A j b) := by
    ext i k
    cases k with
    | inl k => simp [B,assemble]
    | inr k =>
      by_cases he : k = j
      · subst k; simp [B,assemble,hj]
      · simp [B,assemble,he]
  have hc : assemble A f x (insert j s) a = B.updateCol (.inr j) (mixed A x j) := by
    ext i k
    cases k with
    | inl k => simp [B,assemble]
    | inr k =>
      by_cases he : k = j
      · subst k; simp [B,assemble]
      · simp [B,assemble,he]
  rw [hp,hp,hc,mixed,det_updateCol_add,det_updateCol_smul]

theorem stage_prev {j : κ} (hj : j ∉ s) :
    stage A f x (insert j s) → stage A f x s := by
  rintro ⟨a,ha⟩
  by_contra! h
  unfold stage at h
  push Not at h
  rw [insert_det A f x hj,h _,h _,mul_zero,add_zero] at ha
  exact ha rfl

theorem back (h : stage A f x s) : project (law A) f := by
  induction s using Finset.induction_on with
  | empty => exact (start A f x).mp h
  | @insert j s hj ih => exact ih (stage_prev hj h)

theorem sound (h : (box A f x).det ≠ 0) : project (law A) f :=
  back ((complete A f x).mpr h)

theorem stage_exception {j : κ} (hj : j ∉ s)
    (he : ∀ k, k ≠ j → x k = y k)
    (hp : stage A f x s) (h₁ : ¬stage A f x (insert j s))
    (h₂ : ¬stage A f y (insert j s)) : x j = y j := by
  obtain ⟨a,ha⟩ := hp
  have hm (b : Bool) : assemble A f x s (update a j b) = assemble A f y s (update a j b) := by
    ext i k
    cases k with
    | inl k => rfl
    | inr k =>
      by_cases hk : k = j
      · subst k; simp [assemble,hj]
      · simp [assemble,mixed,he k hk]
  unfold stage at h₁ h₂
  push Not at h₁ h₂
  specialize h₁ a
  specialize h₂ a
  rw [insert_det A f x hj] at h₁
  rw [insert_det A f y hj,← hm,← hm] at h₂
  have hn : (assemble A f x s (update a j true)).det ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at h₁
    apply ha
    cases he : a j with
    | true => rwa [← he,update_eq_self] at hz
    | false => rwa [← he,update_eq_self] at h₁
  exact mul_right_cancel₀ hn (add_left_cancel (h₁.trans h₂.symm))

theorem possible [Fintype S] {v : S → K} (hv : Injective v) (hp : project (law A) f) :
    Usually (Fintype.card S) (fun w : κ → S => (box A f (v ∘ w)).det ≠ 0) (Fintype.card κ) := by
  suffices ∀ t : Finset κ, Usually (Fintype.card S)
      (fun w : κ → S => stage A f (v ∘ w) t) t.card by
    simpa only [complete,card_univ] using this univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact always fun w => (start A f _).mpr hp
  | @insert j t hj ih =>
    have h₀ : Usually (Fintype.card S)
        (fun w : κ → S => stage A f (v ∘ w) t → stage A f (v ∘ w) (insert j t)) 1 := by
      apply Usually.one j
      intro w z he h₁ h₂
      simp only [not_imp] at h₁ h₂
      exact hv (stage_exception hj (fun k hk => congrArg v (he k hk)) h₁.1 h₁.2 h₂.2)
    rw [card_insert_of_notMem hj]
    exact (ih.and h₀).map fun _ h => h.2 h.1

end WLMI.Flag
end

/-! # Determinants in quotient coordinates -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ S : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {A : Rep K (ι ⊕ κ)} {f g : Tuple ι} {x y : κ → K} {a : Choice κ}
  {B : Matrix (ι ⊕ κ) (ι ⊕ κ) K}

def Border (A : Rep K (ι ⊕ κ)) (x : κ → K) (B : Matrix (ι ⊕ κ) (ι ⊕ κ) K) :=
  ∀ i j, B i (.inr j) = mixed A x j i

def corner (A : Rep K (ι ⊕ κ)) : Rep K ι := A.submatrix Sum.inl inner
def child (A : Rep K (ι ⊕ κ)) (B : Matrix (ι ⊕ κ) (ι ⊕ κ) K) := corner (B⁻¹ * A)
def book (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) := (box A f x)⁻¹ * A

@[simp] theorem box_in (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) (i j) :
    box A f x i (.inl j) = A i (inner (f j)) := rfl
@[simp] theorem box_out (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) (i j) :
    box A f x i (.inr j) = mixed A x j i := by simp [box,assemble]
theorem box_border (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) : Border A x (box A f x) :=
  box_out A f x

theorem Border.unit (h : Border A x B) (hb : B.det ≠ 0) (i j) :
    (B⁻¹ * A) i (outer (j,false)) + x j * (B⁻¹ * A) i (outer (j,true)) =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) K) i (.inr j) := by
  rw [← nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb)]
  simp only [Matrix.mul_apply,h _ _,mixed,outCol,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.col_apply,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem Border.rank (h : Border A x B) (hb : B.det ≠ 0) (f : Tuple ι) :
    num (child A B) f = B.det⁻¹ * (box A f x).det := by
  let C := (B⁻¹ * A).submatrix Sum.inr (inner ∘ f)
  have hc : B⁻¹ * box A f x = Matrix.fromBlocks (cols (child A B) f) 0 C 1 := by
    ext i j
    cases j with
    | inl j =>
      cases i <;> simp [C,child,corner,Matrix.mul_apply]
    | inr j =>
      have he : (B⁻¹ * box A f x) i (.inr j) = (B⁻¹ * B) i (.inr j) := by
        simp only [Matrix.mul_apply,h _ _,box_out]
      rw [he,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb)]
      cases i <;> simp [Matrix.one_apply]
  have he := congrArg Matrix.det hc
  rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv,det_fromBlocks_zero₁₂,det_one,mul_one] at he
  exact he.symm

theorem Border.kept (h : Border A x B) (hb : B.det ≠ 0) :
    law (child A B) f ↔ (box A f x).det ≠ 0 := by
  rw [law,h.rank hb]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero (inv_ne_zero hb)⟩

theorem Border.no_new (h : Border A x B) (hb : B.det ≠ 0) (hf : law (child A B) f) :
    project (law A) f := sound ((h.kept hb).mp hf)

theorem book_unit (hf : (box A f x).det ≠ 0) (i) (j : ι) :
    book A f x i (inner (f j)) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) K) i (.inl j) := by
  rw [← nonsing_inv_mul (box A f x) (isUnit_iff_ne_zero.mpr hf)]
  simp [book,Matrix.mul_apply]

theorem book_at (hf : (box A f x).det ≠ 0) (i : ι) (e : Color ι) :
    book A f x (.inl i) (inner e) ≠ 0 ↔ (box A (update f i e) x).det ≠ 0 := by
  have hb := box_border A f x
  have he : cols (child A (box A f x)) f = 1 := by
    ext i j
    change book A f x (.inl i) (inner (f j)) = _
    rw [book_unit hf]
    simp [Matrix.one_apply]
  have hm : chart (child A (box A f x)) f = child A (box A f x) := by simp [chart,he]
  have h' : law (child A (box A f x)) f := (hb.kept hf).mpr hf
  rw [← hb.kept hf,law,← exchange h',hm]
  rfl

end WLMI.Flag
end

/-!
# Two evaluations of an external coefficient

A single change to an external column gives a rank one transition map.
For a fixed pivot and a fixed pair of nonzero entries their shortcut
can vanish at only one specialization. No derivative is needed.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ S : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {A : Rep K (ι ⊕ κ)} {f : Tuple ι} {x y : κ → K} {j : κ}

theorem basis_eq (hx : (box A f x).det ≠ 0) :
    box A f x * book A f x = A := by
  rw [book,← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),Matrix.one_mul]

theorem adjust_at (he : ∀ k, k ≠ j → x k = y k)
    (hx : (box A f x).det ≠ 0) (i k : ι ⊕ κ) :
    ((box A f x)⁻¹ * box A f y) i k =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) K) i k +
        if k = Sum.inr j then (y j - x j) * book A f x i (outer (j,true)) else 0 := by
  rw [← nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)]
  cases k with
  | inl k => simp [Matrix.mul_apply]
  | inr k =>
    by_cases h : k = j
    · subst k
      simp only [ite_true,book,Matrix.mul_apply,box_out,mixed,outCol,Matrix.col_apply,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      ring
    · simp [Matrix.mul_apply,mixed,h,he k h]

theorem transition (he : ∀ k, k ≠ j → x k = y k)
    (hx : (box A f x).det ≠ 0) (hy : (box A f y).det ≠ 0)
    (i : ι ⊕ κ) (e : Color (ι ⊕ κ)) :
    book A f x i e = book A f y i e +
      (y j - x j) * book A f x i (outer (j,true)) * book A f y (.inr j) e := by
  have hm : book A f x = ((box A f x)⁻¹ * box A f y) * book A f y := by
    rw [Matrix.mul_assoc,basis_eq hy]; rfl
  conv_lhs => rw [hm,Matrix.mul_apply]
  simp only [adjust_at he hx,add_mul,sum_add_distrib,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,ite_true]

def Short (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K)
    (i : ι ⊕ κ) (j : κ) (e : Color ι) : Prop :=
  (box A f x).det ≠ 0 → book A f x i (outer (j,true)) ≠ 0 →
    book A f x (.inr j) (inner e) ≠ 0 → book A f x i (inner e) ≠ 0

theorem short_event [Fintype S] {v : S → K} (hv : Injective v)
    (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (i : ι ⊕ κ) (j : κ) (e : Color ι) :
    Usually (Fintype.card S) (fun w : κ → S => Short A f (v ∘ w) i j e) 1 := by
  apply Usually.one j
  intro x y he hx hy
  simp only [Short,not_imp,ne_eq,not_not] at hx hy
  have hu := transition (x:=v ∘ x) (y:=v ∘ y) (j:=j)
    (fun k hk => congrArg v (he k hk)) hx.1 hy.1 i (inner e)
  rw [hx.2.2.2,hy.2.2.2,zero_add] at hu
  apply hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_right
    hy.2.2.1)).resolve_right hx.2.1)).symm

def shortcuts (ι κ : Type) [Fintype ι] [Fintype κ] :=
  Fintype.card (ι ⊕ κ) * (Fintype.card κ * (Fintype.card (Color ι) * 1))

theorem short_all [Fintype S] {v : S → K} (hv : Injective v)
    (A : Rep K (ι ⊕ κ)) (f : Tuple ι) :
    Usually (Fintype.card S) (fun w : κ → S => ∀ i j e, Short A f (v ∘ w) i j e)
      (shortcuts ι κ) :=
  Usually.all fun i => Usually.all fun j => Usually.all fun e => short_event hv A f i j e

end WLMI.Flag
end

/-! # External prices can be derived from pure exchange tests -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ S : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {A : Rep K (ι ⊕ κ)} {f : Tuple ι} {x y : κ → K} {j : κ} {e : Color ι}

def Touch (P : Rule (ι ⊕ κ)) (f : Tuple ι) (j : κ) (e : Color ι) :=
  ∃ a, P (update (join f a) (.inr j) (inner e))

def duplicate (A : Rep K (ι ⊕ κ)) (j : κ) (e : Color ι) : Rep K (ι ⊕ κ) :=
  Matrix.of fun i k => if k.1 = Sum.inr j then A i (inner e) else A i k

theorem touch_iff : Touch (law A) f j e ↔ project (law (duplicate A j e)) f := by
  unfold Touch project law num
  apply exists_congr
  intro a
  have hc : cols A (update (join f a) (.inr j) (inner e)) =
      cols (duplicate A j e) (join f a) := by
    ext i k
    rw [cols_apply,cols_apply,Function.update_apply,duplicate,Matrix.of_apply]
    cases k with
    | inl k => simp only [Sum.inl_ne_inr,ite_false]; rfl
    | inr k =>
      change A i (if (Sum.inr k : ι ⊕ κ) = Sum.inr j then _ else _) =
        if (Sum.inr k : ι ⊕ κ) = Sum.inr j then _ else _
      simp only [apply_ite (A i)]
  rw [hc]

theorem touch_det (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (j : κ) (e : Color ι)
    (he : ∀ k, k ≠ j → x k = y k) :
    (box (duplicate A j e) f y).det =
      (1 + y j) * ((box A f x).updateCol (.inr j) (A.col (inner e))).det := by
  rw [← det_updateCol_smul]
  congr 1
  ext i k
  rw [Matrix.updateCol_apply]
  cases k with
  | inl k => simp [duplicate,inner]
  | inr k =>
    by_cases h : k = j
    · subst k; simp [mixed,outCol,duplicate,outer,add_mul]
    · simp [mixed,outCol,duplicate,outer,h,he k h]

theorem external_entry (hx : (box A f x).det ≠ 0) (j : κ) (e : Color ι) :
    book A f x (.inr j) (inner e) ≠ 0 ↔
      ((box A f x).updateCol (.inr j) (A.col (inner e))).det ≠ 0 := by
  let B := box A f x
  let D : Matrix (ι ⊕ κ) ((ι ⊕ κ) ⊕ Color (ι ⊕ κ)) K :=
    Matrix.of fun i => Sum.elim (B i) (A i)
  have hb : cols D Sum.inl = B := rfl
  have hf : num D Sum.inl ≠ 0 := hx
  have hm := exchange hf (.inr j) (.inr (inner e))
  rw [num_change,Matrix.cramer_apply,chart,hb] at hm
  exact hm

theorem touch_of_hit (hx : (box A f x).det ≠ 0)
    (he : book A f x (.inr j) (inner e) ≠ 0) : Touch (law A) f j e := by
  rw [touch_iff]
  apply sound (x := update x j 0)
  rw [touch_det (x:=x) _ _ _ _ (by intro k hk; simp [hk]),update_self,add_zero,one_mul]
  exact (external_entry hx j e).mp he

theorem hit [Fintype S] {v : S → K} (hv : Injective v)
    (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (j : κ) (e : Color ι) :
    Usually (Fintype.card S) (fun w : κ → S =>
      (box A f (v ∘ w)).det ≠ 0 → (book A f (v ∘ w) (.inr j) (inner e) ≠ 0 ↔
        Touch (law A) f j e)) (Fintype.card κ) := by
  by_cases h : Touch (law A) f j e
  · apply (possible hv (touch_iff.mp h)).map
    intro w hw hx
    rw [touch_det (x:=v ∘ w) _ _ _ _ (fun _ _ => rfl)] at hw
    exact ⟨fun _ => h,fun _ => (external_entry hx _ _).mpr (right_ne_zero_of_mul hw)⟩
  · exact always fun _ hx => ⟨fun hh => touch_of_hit hx hh,fun ht => False.elim (h ht)⟩

structure Reliable (A : Rep K (ι ⊕ κ)) (f : Tuple ι) (x : κ → K) : Prop where
  ok : (box A f x).det ≠ 0
  short : ∀ i j e, Short A f x i j e
  hits : ∀ j e, book A f x (.inr j) (inner e) ≠ 0 ↔ Touch (law A) f j e

def risk (ι κ : Type) [Fintype ι] [Fintype κ] :=
  Fintype.card κ + shortcuts ι κ + Fintype.card κ * (Fintype.card (Color ι)*Fintype.card κ)

theorem reliable [Fintype S] {v : S → K} (hv : Injective v)
    (hp : project (law A) f) :
    Usually (Fintype.card S) (fun w : κ → S => Reliable A f (v ∘ w)) (risk ι κ) := by
  apply (((possible hv hp).and (short_all hv A f)).and
    (Usually.all fun j => Usually.all fun e => hit hv A f j e)).map
  exact fun _ h => ⟨h.1.1,h.1.2,fun j e => h.2 j e h.1.1⟩

end WLMI.Flag
end
