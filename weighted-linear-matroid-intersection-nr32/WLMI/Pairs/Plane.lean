import WLMI.Pairs.RepairCost

/-! # Transport across a reordering of the pairs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {K ι κ μ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {A U : Rep K ι} {a : Choice ι} {w : ι → ℝ} {p z : Paint ι}
  {E M : ℝ}

def hue (e : κ ≃ ι) : Color κ ≃ Color ι := Equiv.prodCongr e (Equiv.refl _)

def label (e : κ ≃ ι) (A : Rep K ι) : Rep K κ := A.submatrix e (hue e)
def ink (e : κ ≃ ι) (p : Paint ι) : Paint κ := p ∘ hue e
def change (e : κ ≃ ι) (f : Tuple ι) : Tuple κ := fun i => (hue e).symm (f (e i))

theorem label_apply (e : κ ≃ ι) (A : Rep K ι) (i j) :
    label e A i j = A (e i) (hue e j) := rfl

@[simp] theorem label_back (e : κ ≃ ι) (A : Rep K ι) :
    label e.symm (label e A) = A := by
  ext i j
  simp [label_apply,hue,Prod.map]

@[simp] theorem ink_back (e : κ ≃ ι) (p : Paint ι) :
    ink e.symm (ink e p) = p := by
  funext j
  simp [ink,hue,Prod.map]

@[simp] theorem choice_back (e : κ ≃ ι) (a : Choice ι) : a ∘ e ∘ e.symm = a := by
  funext i; simp

@[simp] theorem change_back (e : κ ≃ ι) (f : Tuple ι) :
    change e.symm (change e f) = f := by
  funext i; simp [change,hue,Prod.map]

theorem change_pick (e : κ ≃ ι) (a : Choice ι) : change e (pick a) = pick (a ∘ e) := by
  funext i; simp [change,pick,hue,Prod.map]

theorem change_update (e : κ ≃ ι) (f : Tuple ι) (i : ι) (j : Color ι) :
    change e (update f i j) = update (change e f) (e.symm i) ((hue e).symm j) := by
  funext r
  by_cases h : r = e.symm i
  · subst r; simp [change]
  · have hn : e r ≠ i := fun h' => h (e.eq_symm_apply.mpr h')
    simp [change,h,hn]

theorem change_num (e : κ ≃ ι) (A : Rep K ι) (f : Tuple ι) :
    num (label e A) (change e f) = num A f := by
  have hh : cols (label e A) (change e f) = (cols A f).submatrix e e := by
    ext i j; simp [label_apply,change]
  rw [num,hh,Matrix.det_submatrix_equiv_self]; rfl

theorem change_law (e : κ ≃ ι) (A : Rep K ι) (f : Tuple ι) :
    law (label e A) (change e f) ↔ law A f := by
  rw [law,change_num]; rfl

@[simp] theorem label_pick (e : κ ≃ ι) (A : Rep K ι) (a : Choice ι) :
    law (label e A) (pick (a ∘ e)) ↔ law A (pick a) := by rw [← change_pick,change_law]

theorem change_gain (e : κ ≃ ι) (p : Paint ι) (f : Tuple ι) :
    gain (ink e p) (change e f) = gain p f := by
  simp only [gain,change,ink,Function.comp_apply,Equiv.apply_symm_apply]
  exact Equiv.sum_comp e (p ∘ f)

theorem diff_ink (e : κ ≃ ι) (p : Paint ι) : diff (ink e p) = diff p ∘ e := rfl

theorem pair_gain (e : κ ≃ ι) (w : ι → ℝ) (a : Choice ι) :
    gainR (w ∘ e) (a ∘ e) = gainR w a := Equiv.sum_comp e (red w ∘ pick a)

theorem Aim.label (h : Aim (law A) w a E) (e : κ ≃ ι) :
    Aim (law (Flag.label e A)) (w ∘ e) (a ∘ e) E := by
  refine ⟨(label_pick ..).mpr h.live,fun b hb => ?_⟩
  have hh := (label_pick e.symm _ b).mpr hb
  rw [label_back] at hh
  rw [pair_gain,← pair_gain e.symm]
  simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact h.best _ hh

theorem Filter.label (h : Filter (law A) (law U) p) (e : κ ≃ ι) :
    Filter (law (Flag.label e A)) (law (Flag.label e U)) (ink e p) := by
  have hu (f : Tuple κ) : law (Flag.label e U) f ↔ law U (change e.symm f) := by
    rw [← change_law e.symm, label_back]
  have ha (f : Tuple κ) : law (Flag.label e A) f ↔ law A (change e.symm f) := by
    rw [← change_law e.symm, label_back]
  have hp (f : Tuple κ) : gain (ink e p) f = gain p (change e.symm f) := by
    rw [← change_gain e.symm,ink_back]
  refine ⟨fun f hf => (ha f).mpr (h.old ((hu f).mp hf)),?_,?_⟩
  · intro f g hf hg
    rw [hp,hp]; exact h.max ((hu f).mp hf) ((ha g).mp hg)
  · intro f g hf hg he
    rw [hp,hp] at he
    exact (hu g).mpr (h.all ((hu f).mp hf) ((ha g).mp hg) he)

theorem change_arc (e : κ ≃ ι) (A : Rep K ι) (a : Choice ι) (i j) :
    Arc (law (label e A)) (a ∘ e) i j ↔ Arc (law A) a (e i) (hue e j) := by
  rw [Arc,Arc,← change_law e A,change_update,change_pick,Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

theorem Bonds.label (h : Bonds (law A) (law U) a z E M) (e : κ ≃ ι) :
    Bonds (law (Flag.label e A)) (law (Flag.label e U)) (a ∘ e) (ink e z) E M :=
  ⟨fun i j hh => h.all (e i) (hue e j) ((change_arc ..).mp hh),
    fun i j hh hn => h.gap (e i) (hue e j) ((change_arc ..).mp hh)
      (fun hu => hn ((change_arc ..).mpr hu))⟩

theorem Flat.label (h : Flat p z) (e : κ ≃ ι) : Flat (ink e p) (ink e z) :=
  fun _ _ h' => h _ _ h'

end WLMI.Flag
end

/-! # Protecting a projection with no supplied completion -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Matrix Function LV
variable {K S ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype S] {v : S → K}
  {A : Rep K (ι ⊕ κ)} {a : Choice (ι ⊕ κ)}

def gross (A : Rep K ι) (x : ι → K) :=
  Matrix.of fun i j => A i (j,false) + x j * A i (j,true)

theorem gross_empty (D : Rep K ι) (x : ι → K) :
    (gross D x).det = (box (label (Equiv.emptySum Empty ι) D) Empty.elim x).det := by
  let e := Equiv.emptySum Empty ι
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  cases j with
  | inl j => cases j
  | inr j => rw [box_out]; rfl

theorem gross_ok (hv : Injective v) {D : Rep K ι} {b : Choice ι} (hb : law D (pick b)) :
    Usually (Fintype.card S) (fun w : ι → S => (gross D (v ∘ w)).det ≠ 0) (Fintype.card ι) := by
  simp_rw [gross_empty]
  apply possible hv
  refine ⟨b,?_⟩
  have he : join (ι:=Empty) Empty.elim b = pick (b ∘ Equiv.emptySum Empty ι) := by
    funext j; cases j with | inr => rfl | inl h => cases h
  rw [he,label_pick]; exact hb

theorem border_gross (A : Rep K (ι ⊕ κ)) (x : ι ⊕ κ → K) :
    Border A (x ∘ Sum.inr) (gross A x) := fun _ _ => rfl

def projected (A : Rep K (ι ⊕ κ)) (x : ι ⊕ κ → K) := child A (gross A x)

theorem outer_event {P : (κ → S) → Prop} {b : ℕ} (h : Usually (Fintype.card S) P b) :
    Usually (Fintype.card S) (fun w : ι ⊕ κ → S => P (w ∘ Sum.inr)) b := by
  have h' : Usually (Fintype.card S) (fun z : (ι → S) × (κ → S) => P z.2) (0+b) :=
    Usually.fiber (Q:=fun _ => True) (always (fun _ => trivial)) (fun _ _ => h)
  rw [zero_add] at h'
  exact h'.pull (Equiv.sumArrowEquivProdArrow ι κ S)

def faith (A : Rep K (ι ⊕ κ)) (a : Choice (ι ⊕ κ)) (x : ι ⊕ κ → K) :=
  (gross A x).det ≠ 0 ∧ Protect (project (law A)) (law (projected A x)) (pick (left a))

theorem projected_ok (hv : Injective v) (ha : law A (pick a)) :
    Usually (Fintype.card S) (fun w : ι ⊕ κ → S => faith A a (v ∘ w))
      (Fintype.card (ι ⊕ κ) + quota ι κ) := by
  have hs : project (law A) (pick (left a)) := by
    exact ⟨right a,by rw [← pick_cat,cat_eq]; exact ha⟩
  apply ((gross_ok hv ha).and (outer_event (ι:=ι) (shield_event hv hs))).map
  exact fun w h => ⟨h.1,h.2.protect (border_gross A (v ∘ w)) h.1⟩

theorem gross_label (e : κ ≃ ι) (D : Rep K ι) (x : ι → K) :
    gross (label e D) (x ∘ e) = (gross D x).submatrix e e := by
  ext i j; rfl

theorem normalized_label (e : κ ≃ ι) (D : Rep K ι) (U : Matrix ι ι K) :
    (U.submatrix e e)⁻¹ * label e D = label e (U⁻¹ * D) := by
  rw [Matrix.inv_submatrix_equiv,label,Matrix.submatrix_mul_equiv]; rfl

theorem cut_label (e : κ ≃ ι) (D : Rep K ι) (x : ι → ℝ) (p : Paint ι) :
    cut (label e D) (x ∘ e) (ink e p) = label e (cut D x p) := rfl

end WLMI.Flag
end

/-! # Changing to a specified square coordinate system, with full costs -/
noncomputable section
namespace WLMI.Flag
open Matrix Model Model.Build Gauss
variable {K : Type} [Field K] [DecidableEq K] {n m t c d : ℕ}

def fillFamily {X : Type} {f : X → Family K n}
    (p : Build K (fun z : (X × Fin n) × Color (Fin n) => f z.1.1 z.1.2 z.2) t) :
    Build K f (1+n*((1+n*((8+t)+(8+t)+1+3)+2)+3)) :=
  table (f:=fun x i => fun j => f x i j)
    (colorTable (f:=fun z : X × Fin n => fun j => f z.1 z.2 j) p)

def normalize (z : Sq K n × Family K n) := z.1⁻¹ * z.2

def invCode (E : Rect K n n t) : Build K (fun A : Sq K n => A⁻¹)
    (1000*(n+1)^2+t) := by
  apply Build.limit
  · apply Build.equal (f:=fun A : Sq K n =>
      (if A.det = 0 then none else Option.some A⁻¹).getD 0)
    · exact getD (Gauss.inverseCode E) Gauss.zeroCode
    · intro A
      by_cases hz : A.det = 0
      · simp [hz,Matrix.nonsing_inv_apply_not_isUnit A (by rw [hz]; simp)]
      · simp [hz]
  · rcases le_total 2 (1+n*(4+n*5)) with h|h
    · rw [max_eq_left h]; ring_nf; omega
    · rw [max_eq_right h]; ring_nf; omega

def multiplyFamily (P : MM.Product K n (n+n) n c) :
    Build K (fun z : Sq K n × Family K n => z.1 * z.2) (1500*(n+1)^2+c) := by
  apply Build.limit
  · apply Build.equal (f:=fun z : Sq K n × Family K n =>
      let T := MM.mul z.1 (front z.2)
      Matrix.of fun i e => T i (tag e))
    · apply Build.seq (f:=fun z : Sq K n × Family K n => MM.mul z.1 (front z.2))
        (g:=fun T : Tab K n (n+n) => Matrix.of fun i e => T i (tag e))
      · exact (pair (atom .fst) ((atom .snd).seq frontCode)).seq P
      · apply fillFamily
        simp only [Matrix.of_apply]
        chrom
    · intro z
      ext i j
      simp [MM.mul,front,Matrix.mul_apply]
  · ring_nf; omega

def normalizeCode (E : Rect K n n t) (P : MM.Product K n (n+n) n c) :
    Build K (@normalize K _ n) (3000*(n+1)^2+t+c) :=
  (((pair ((atom .fst).seq (invCode E)) (atom .snd)).seq (multiplyFamily P))).limit
    (by ring_nf; omega)

abbrev Glass (K : Type) [Field K] [DecidableEq K] (n t : ℕ) :=
  Build K (@normalize K _ n) t

def composeCols : Build K (fun z : Family K n × Colors n => cols z.1 (pick z.2))
    (500*(n+1)^2) := by
  apply Build.limit
  · apply Gauss.fill
    simp only [cols_apply,pick]
    chrom
  · ring_nf; omega

def chartCode (L : Glass K n t) :
    Build K (fun z : Family K n × Colors n => chart z.1 (pick z.2))
      (600*(n+1)^2+t) :=
  ((pair composeCols (atom .fst)).seq L).limit (by ring_nf; omega)

def supportCode (L : Glass K n t) : Build K (fun z : Family K n × Colors n =>
    adjacent (chart z.1 (pick z.2)) z.2) (1500*(n+1)^2+t) :=
  ((pair (chartCode L) (atom .snd)).seq adjacentCode).limit (by ring_nf; omega)

def cutCode : Build K (fun z : Family K n × Wt n × Price n => cut z.1 z.2.1 z.2.2)
    (1200*(n+1)^2) := by
  apply Build.limit
  · apply fillFamily
    simp only [cut_apply]
    chrom
  · norm_num; ring_nf; omega

def grossCode : Build K (fun z : Family K n × (Fin n → K) => gross z.1 z.2)
    (500*(n+1)^2) := by
  apply Build.limit
  · apply Gauss.fill
    simp only [gross,Matrix.of_apply]
    chrom
  · ring_nf; omega

end WLMI.Flag
end

/-! # Front and back panels of a two-color table -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Model Model.Build Matrix Gauss
variable {K X Y : Type} [Field K] [DecidableEq K] {n m t c d : ℕ}

abbrev Slice (n m : ℕ) := Fin n ⊕ Fin m
abbrev Part (K : Type) (n m : ℕ) := Rep K (Slice n m)
abbrev Vec (X : Type) (n : ℕ) := Fin n → X

def slot (n m : ℕ) : Slice n m ≃ Fin (n+m) := finSumFinEquiv

def lo (m : ℕ) (i : Fin n) : Fin (n+m) := Fin.castAdd m i
def hi (n : ℕ) (j : Fin m) : Fin (n+m) := Fin.natAdd n j

def beforeAt (m : ℕ) (e : Color (Fin n)) : Color (Fin (n+m)) := (lo m e.1,e.2)

def divide (A : Family K (n+m)) : Part K n m := label (slot n m) A

def headV (u : Vec X (n+m)) : Vec X n := fun i => u (lo m i)
def tailV (u : Vec X (n+m)) : Vec X m := fun i => u (hi n i)
def catV (a : Vec X n) (b : Vec X m) : Vec X (n+m) :=
  fun i => Sum.elim a b ((slot n m).symm i)

@[simp] theorem cat_first (a : Vec X n) (b : Vec X m) (j : Fin n) : catV a b (lo m j) = a j := by
  change Sum.elim a b ((slot n m).symm ((slot n m) (.inl j))) = _
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem cat_last (a : Vec X n) (b : Vec X m) (j : Fin m) : catV a b (hi n j) = b j := by
  change Sum.elim a b ((slot n m).symm ((slot n m) (.inr j))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem cat_slot (a : Vec X n) (b : Vec X m) :
    catV a b ∘ slot n m = Sum.elim a b := by
  funext i; simp only [catV,Function.comp_apply,Equiv.symm_apply_apply]

def loV (m : ℕ) : Build K (fun i : Fin n => lo m i) 2 := atom .front
def hiV (n : ℕ) : Build K (fun i : Fin m => hi n i) 2 := atom .back

def headCode : Build K (@headV X n m) (30*(n+1)) := by
  apply Build.limit
  · unfold headV; apply table; exact Build.read (atom .fst) ((atom .snd).seq (loV m))
  · omega
def tailCode : Build K (@tailV X n m) (30*(m+1)) := by
  apply Build.limit
  · unfold tailV; apply table; exact Build.read (atom .fst) ((atom .snd).seq (hiV n))
  · omega

def catCode (n m : ℕ) : Build K (fun z : Vec X n × Vec X m => catV z.1 z.2)
    (100*(n+m+1)) := by
  apply Build.limit
  · unfold catV
    apply table
    refine' (casesS (K:=K) (p:=fun z : (Vec X n × Vec X m) × Fin (n+m) => (slot n m).symm z.2)
      (f:=fun z i => z.1.1 i) (g:=fun z j => z.1.2 j)
      ((atom .snd).seq (atom .separate)) _ _).equal _
    rotate_left 2
    · chrom
    · chrom
    · intro z; cases (slot n m).symm z.2 <;> rfl
  · norm_num; omega

def crop (A : Family K (n+m)) : Family K n :=
  A.submatrix (lo m) (beforeAt m)

def cropCode : Build K (@crop K n m) (500*(n+1)^2) := by
  apply Build.limit
  · apply fillFamily
    simp only [crop,Matrix.submatrix_apply,beforeAt]
    apply atColor
    · exact Build.read (atom .fst).proj₁ ((atom .fst).proj₂.seq (loV m))
    · exact pair ((atom .snd).proj₁.seq (loV m)) (atom .snd).proj₂
  · ring_nf; omega

def quotient (A : Family K (n+m)) (x : Vec K (n+m)) : Family K n :=
  crop (normalize (gross A x,A))

theorem quotient_eq (A : Family K (n+m)) (x : Vec K (n+m)) :
    quotient A x = projected (divide A) (x ∘ slot n m) := by
  rw [projected,divide,gross_label,child,normalized_label]
  rfl

def quotientCode (L : Glass K (n+m) t) :
    Build K (fun z : Family K (n+m) × Vec K (n+m) => (quotient z.1 z.2 : Family K n))
      (1500*(n+m+1)^2+t) := by
  apply Build.limit
  · exact (((pair grossCode (atom .fst)).seq L).seq cropCode)
  · ring_nf; omega

end WLMI.Flag
end

/-! # A mixed pivot and propagation of exterior prices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Model Model.Build Matrix Gauss
variable {K : Type} [Field K] [DecidableEq K] {n m t : ℕ}

def form (A : Family K (n+m)) (b : Colors n) (x : Vec K m) : Sq K (n+m) :=
  Matrix.of fun i =>
    catV (fun j => A i (lo m j,b j))
      (fun k => A i (hi n k,false) + x k * A i (hi n k,true))

theorem form_slot (A : Family K (n+m)) (b : Colors n) (x : Vec K m) :
    (form A b x).submatrix (slot n m) (slot n m) = box (divide A) (pick b) x := by
  ext i j
  cases j with
  | inl j =>
    rw [submatrix_apply,form,Matrix.of_apply,box_in]
    change catV _ _ (lo m j) = _
    rw [cat_first]; rfl
  | inr k =>
    rw [submatrix_apply,form,Matrix.of_apply,box_out]
    change catV _ _ (hi n k) = _
    rw [cat_last]; rfl

def frame (A : Family K (n+m)) (b : Colors n) (x : Vec K m) :=
  normalize (form A b x,A)

theorem frame_eq (A : Family K (n+m)) (b : Colors n) (x : Vec K m) :
    divide (frame A b x) = book (divide A) (pick b) x := by
  rw [book,← form_slot,divide,divide,normalized_label]; rfl

abbrev Axes (K : Type) (n m : ℕ) := Family K (n+m) × Colors n × Vec K m

def formCode : Build K (fun z : Axes K n m => form z.1 z.2.1 z.2.2)
    (1000*(n+m+1)^2) := by
  apply Build.limit
  · apply table (f:=fun (z : Axes K n m) i => fun j => form z.1 z.2.1 z.2.2 i j)
    apply Build.seq (q:=catCode (X:=K) n m)
      (f:=fun z : Axes K n m × Fin (n+m) =>
        ((fun j => z.1.1 z.2 (lo m j,z.1.2.1 j)), fun k =>
           z.1.1 z.2 (hi n k,false) + z.1.2.2 k * z.1.1 z.2 (hi n k,true)))
    apply pair
    · apply table
      apply atColor
      · chrom
      · apply pair
        · exact (atom .snd).seq (loV m)
        · chrom
    · apply table
      apply kadd
      · apply atColor
        · chrom
        · exact pair ((atom .snd).seq (hiV n)) (atom .no)
      · apply kmul
        · chrom
        · apply atColor
          · chrom
          · exact pair ((atom .snd).seq (hiV n)) (atom .yes)
  · ring_nf; omega

def frameCode (L : Glass K (n+m) t) :
    Build K (fun z : Axes K n m => frame z.1 z.2.1 z.2.2)
    (1200*(n+m+1)^2+t) := ((pair formCode (atom .fst)).seq L).limit (by ring_nf; omega)

def meet (D : Family K (n+m)) (j : Fin m) (e : Color (Fin n)) :=
  if D (hi n j) (beforeAt m e) = 0 then false else true

def rates (D : Family K (n+m)) (p : Price n) : Wt m :=
  fun j => max 0 (high p (meet D j))

theorem rates_eq {A : Family K (n+m)} {b : Colors n} {x : Vec K m}
    (h : Reliable (divide A) (pick b) x) (p : Price n) :
    rates (frame A b x) p = levels (law (divide A)) (pick b) p := by
  funext j
  apply high_top
  intro e
  rw [← h.hits,← frame_eq]
  simp only [meet]
  change (if divide (frame A b x) (.inr j) (inner e) = 0 then false else true) = true ↔ _
  split <;> simp [*]

def ratesCode : Build K (fun z : Family K (n+m) × Price n => (rates z.1 z.2 : Wt m))
    (3000*(n+m+1)^2) := by
  apply Build.limit
  · unfold rates
    apply table
    apply share (f:=fun z : (Family K (n+m) × Price n) × Fin m => high z.1.2 (meet z.1.1 z.2))
      (g:=fun _ u => max 0 u)
    · apply highCode (f:=fun z : (Family K (n+m) × Price n) × Fin m => z.1.2)
      · chrom
      · unfold meet beforeAt
        apply Build.cond
        · apply isZero
          apply atColor
          · apply Build.read
            · chrom
            · exact (atom .fst).proj₂.seq (hiV n)
          · exact pair ((atom .snd).proj₁.seq (loV m)) (atom .snd).proj₂
        · exact atom .no
        · exact atom .yes
    · simp only [max_def]; chrom
  · norm_num; ring_nf; omega

end WLMI.Flag
end
