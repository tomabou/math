import WLMI.Pairs.Touch

/-!
# Lifting an entire filtration

The outside prices are fixed by pure minor tests and hence independent
of the evaluation point. They cancel out of every transversal comparison.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {A : Rep K (ι ⊕ κ)} {f g : Tuple ι} {x : κ → K} {j : κ} {e : Color ι}
  {P : Rule (ι ⊕ κ)} {Q : Rule ι} {p : Paint ι}

open scoped Classical in
def top (H : Color ι → Prop) (p : Paint ι) :=
  (insert 0 ((univ.filter H).image p)).max' (insert_nonempty _ _)

theorem below_top {H : Color ι → Prop} (h : H e) (p : Paint ι) : p e ≤ top H p := by
  classical
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

theorem top_nonneg (H : Color ι → Prop) (p : Paint ι) : 0 ≤ top H p :=
  le_max' _ _ (mem_insert_self _ _)

theorem top_le {H : Color ι → Prop} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ e, H e → p e ≤ b) : top H p ≤ b := by
  classical
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl|he
  · exact hb
  · obtain ⟨e,hm,rfl⟩ := mem_image.mp he
    exact h e (mem_filter.mp hm).2

def levels (P : Rule (ι ⊕ κ)) (f : Tuple ι) (p : Paint ι) (j : κ) := top (Touch P f j) p
def spread (p : Paint ι) (v : κ → ℝ) : Paint (ι ⊕ κ) :=
  fun e => Sum.elim (fun i => p (i,e.2)) v e.1
def rows (p : Paint ι) (f : Tuple ι) (v : κ → ℝ) := Sum.elim (p ∘ f) v
def reflect (A : Rep K (ι ⊕ κ)) (x : κ → K) (f : Tuple ι) (p : Paint ι) (v : κ → ℝ) :=
  cut (book A f x) (rows p f v) (spread p v)

@[simp] theorem spread_in (p : Paint ι) (v : κ → ℝ) (e : Color ι) :
    spread p v (inner e) = p e := rfl
@[simp] theorem spread_out (p : Paint ι) (v : κ → ℝ) (e : Color κ) :
    spread p v (outer e) = v e.1 := rfl

theorem Reliable.in_le (hr : Reliable A f x) (hu : Dom (project (law A)) f p)
    (i : ι ⊕ κ) (e : Color ι) (h : book A f x i (inner e) ≠ 0) :
    p e ≤ rows p f (levels (law A) f p) i := by
  cases i with
  | inl i => exact hu i e (sound ((book_at hr.ok i e).mp h))
  | inr j => exact below_top ((hr.hits j e).mp h) p

theorem Reliable.out_le (hr : Reliable A f x) (hu : Dom (project (law A)) f p)
    (hp : ∀ e, 0 ≤ p e) (i : ι ⊕ κ) (j : κ)
    (h : book A f x i (outer (j,true)) ≠ 0) :
    levels (law A) f p j ≤ rows p f (levels (law A) f p) i := by
  apply top_le
  · cases i with
    | inl i => exact hp _
    | inr k => exact top_nonneg _ _
  · intro e he
    exact hr.in_le hu i e (hr.short i j e hr.ok h ((hr.hits j e).mpr he))

theorem Reliable.upper (hr : Reliable A f x) (hu : Dom (project (law A)) f p)
    (hp : ∀ e, 0 ≤ p e) :
    Upper (book A f x) (rows p f (levels (law A) f p)) (spread p (levels (law A) f p)) := by
  rintro i ⟨j,b⟩ h
  cases j with
  | inl j => exact hr.in_le hu i (j,b) h
  | inr j =>
    by_cases he : i = .inr j
    · subst i; exact le_rfl
    cases b with
    | true => exact hr.out_le hu hp i j h
    | false =>
      apply hr.out_le hu hp i j
      intro hz
      have hb := (box_border A f x).unit hr.ok i j
      change book A f x i (outer (j,false)) + x j * book A f x i (outer (j,true)) = _ at hb
      rw [hz,mul_zero,add_zero,Matrix.one_apply,ite_eq_right he] at hb
      exact h hb

theorem gain_join (p : Paint ι) (v : κ → ℝ) (g : Tuple ι) (a : Choice κ) :
    gain (spread p v) (join g a) = gain p g + ∑ j, v j := by
  rw [gain,Fintype.sum_sum_type]; rfl

theorem rows_sum (p : Paint ι) (v : κ → ℝ) (f : Tuple ι) :
    ∑ i, rows p f v i = gain p f + ∑ j, v j := by rw [Fintype.sum_sum_type]; rfl

def result (P : Rule (ι ⊕ κ)) (f : Tuple ι) (p : Paint ι) (v : κ → ℝ) :
    Rule (ι ⊕ κ) := fun a =>
  P a ∧ gain (spread p v) a = gain p f + ∑ j, v j

theorem reflected {v : κ → ℝ} (hx : (box A f x).det ≠ 0)
    (hu : Upper (book A f x) (rows p f v) (spread p v)) :
    law (reflect A x f p v) = result (law A) f p v := by
  funext a
  apply propext
  rw [law,reflect,hu.kept,rows_sum,book,num_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact and_congr ⟨right_ne_zero_of_mul,mul_ne_zero (inv_ne_zero hx)⟩ Iff.rfl

theorem Reliable.reflect (hr : Reliable A f x) (hu : Dom (project (law A)) f p)
    (hp : ∀ e, 0 ≤ p e) :
    law (WLMI.Flag.reflect A x f p (levels (law A) f p)) =
      result (law A) f p (levels (law A) f p) :=
  reflected hr.ok (hr.upper hu hp)

theorem Reliable.filter (hr : Reliable A f x) (hu : Dom (project (law A)) f p)
    (hp : ∀ e, 0 ≤ p e) :
    Filter (law A) (result (law A) f p (levels (law A) f p)) (spread p (levels (law A) f p)) := by
  have he : law (book A f x) = law A := by
    funext a
    apply propext
    rw [law,book,num_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact ⟨right_ne_zero_of_mul,mul_ne_zero (inv_ne_zero hr.ok)⟩
  have hh := (hr.upper hu hp).filter
  rw [he] at hh
  rw [← hr.reflect hu hp]
  exact hh

end WLMI.Flag
end

/-!
# Protecting one reference basis

Only one reference transversal and its one-column exchanges have to
survive a specialization. The prices output by the subsolver may depend
arbitrarily on that specialization. Its output basis is lifted at a fresh
evaluation point.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ S α : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype S]
  {A : Rep K (ι ⊕ κ)} {f g : ι → α} {v : S → K}
  {P Q R : Law ι α} {p : α → ℝ}

theorem Exchange.opt (hP : Exchange P) (hf : P f) (hd : Dom P f p) (hg : P g) :
    gain p g ≤ gain p f := by
  obtain ⟨σ,hσ⟩ := hP hf hg
  unfold gain
  rw [← Equiv.sum_comp σ (fun i => p (f i))]
  exact sum_le_sum fun i _ => hd _ _ (hσ i)

theorem dom_of_opt (h : ∀ g, P g → gain p g ≤ gain p f) : Dom P f p := by
  intro i e he
  have := h _ he
  rw [gain_change] at this
  linarith

theorem project_exchange (hv : Injective v) (h : Fintype.card κ + Fintype.card κ <
    Fintype.card S) (A : Rep K (ι ⊕ κ)) : Exchange (project (law A)) := by
  intro f g hf hg
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,hf',hg'⟩ := ((possible hv hf).and (possible hv hg)).exists h
  have hb := box_border A f (v ∘ w)
  obtain ⟨σ,hσ⟩ := represented _ ((hb.kept hf').mpr hf') ((hb.kept hf').mpr hg')
  exact ⟨σ,fun i => hb.no_new hf' (hσ i)⟩

structure Protect (P Q : Law ι α) (f : ι → α) : Prop where
  sub : ∀ ⦃g⦄, Q g → P g
  basis : Q f
  swap : ∀ i e, P (update f i e) → Q (update f i e)

theorem Protect.dom (h : Protect P Q f) (hd : Dom Q f p) : Dom P f p :=
  fun i e he => hd i e (h.swap i e he)

theorem Protect.transport (h : Protect P Q f) (hp : Exchange P)
    (k : Filter Q R p) (hf : R f) (hg : R g) : Dom P g p := by
  apply dom_of_opt
  intro a ha
  exact (hp.opt (h.sub h.basis) (h.dom (k.dom hf)) ha).trans_eq ((k.iff hg).mp hf).2

variable {a b : Tuple ι} {u : Paint ι}
  {X : Rule ι} {x : κ → K} {B : Matrix (ι ⊕ κ) (ι ⊕ κ) K}

def shield (A : Rep K (ι ⊕ κ)) (a : Tuple ι) (x : κ → K) :=
  (box A a x).det ≠ 0 ∧ ∀ i e, project (law A) (update a i e) →
    (box A (update a i e) x).det ≠ 0

def quota (ι κ : Type) [Fintype ι] [Fintype κ] :=
  Fintype.card κ + Fintype.card ι * (Fintype.card (Color ι)*Fintype.card κ)

theorem shield_event (hv : Injective v) (ha : project (law A) a) :
    Usually (Fintype.card S) (fun w : κ → S => shield A a (v ∘ w)) (quota ι κ) := by
  apply Usually.and (possible hv ha)
  apply Usually.all
  intro i
  apply Usually.all
  intro e
  by_cases h : project (law A) (update a i e)
  · exact (possible hv h).map fun _ hh _ => hh
  · exact always fun _ he => False.elim (h he)

theorem shield.protect (h : shield A a x) (hB : Border A x B) (hb : B.det ≠ 0) :
    Protect (project (law A)) (law (child A B)) a :=
  ⟨fun _ hg => hB.no_new hb hg,(hB.kept hb).mpr h.1,
    fun i e he => (hB.kept hb).mpr (h.2 i e he)⟩

theorem Protect.recover {D : Rep K ι}
    (h : Protect (project (law A)) (law D) a) (hp : Exchange (project (law A)))
    (k : Filter (law D) X u) (ha : X a) (hb : X b) (hu : ∀ e, 0 ≤ u e)
    (hr : Reliable A b x) :
    let l := levels (law A) b u
    let Y := law (reflect A x b u l)
    Filter (law A) Y (spread u l) ∧
    (∀ z, law A (join a z) → Y (join a z)) ∧
    ∀ g z, Y (join g z) ↔ law A (join g z) ∧ gain u g = gain u a := by
  have hd := h.transport hp k ha hb
  dsimp only
  rw [hr.reflect hd hu]
  refine ⟨hr.filter hd hu,?_,?_⟩
  · intro z hz
    exact ⟨hz,by rw [gain_join,((k.iff hb).mp ha).2]⟩
  · intro g z
    rw [result,gain_join,add_left_inj,((k.iff hb).mp ha).2]

end WLMI.Flag
end

/-! # Objectives of pairs and propagation of a fixed reference choice -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {P Q R : Rule ι} {p q z : Paint ι} {w v : ι → ℝ}
  {a b : Choice ι} {E H D : ℝ}

def red (w : ι → ℝ) : Paint ι := fun e => if e.2 then w e.1 else 0
def diff (p : Paint ι) (i : ι) := p (i,true) - p (i,false)
def gainR (w : ι → ℝ) (a : Choice ι) := gain (red w) (pick a)
def Better (P : Rule ι) (w : ι → ℝ) (a : Choice ι) (E : ℝ) :=
  ∀ b, P (pick b) → gainR w b ≤ gainR w a + E

structure Aim (P : Rule ι) (w : ι → ℝ) (a : Choice ι) (E : ℝ) : Prop where
  live : P (pick a)
  best : Better P w a E

def Flat (p z : Paint ι) := ∀ i j, p i = p j → z i = z j

theorem along {h : Choice ι} (p : Paint ι) :
    gainR (diff p) h = gain p (pick h) - ∑ i, p (i,false) := by
  unfold gainR gain
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases he : h i <;> simp [red,pick,diff,he]

theorem Filter.equal (h : Filter P Q p) (he : Flat p z) (hp : Exchange P)
    {f g} (hf : Q f) (hg : Q g) : gain z g = gain z f := by
  obtain ⟨σ,hσ⟩ := h.exchange hp hf hg
  refine (sum_congr rfl ?_).trans (Equiv.sum_comp σ (z ∘ f))
  exact fun i _ => he _ _ ((h.local_iff hf _ _).mp (hσ i)).2

theorem gainR_sub (w v : ι → ℝ) (b : Choice ι) :
    gainR (w-v) b = gainR w b - gainR v b := by
  unfold gainR gain
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by cases h : b i <;> simp [red,pick,h]

theorem Aim.restrict (h : Aim P w a E) (hs : ∀ b, Q (pick b) → P (pick b))
    (ha : Q (pick a)) : Aim Q w a E :=
  ⟨ha,fun b hb => h.best b (hs b hb)⟩

theorem Aim.correct (h : Aim P w a E) (k : Filter P Q p) (he : Flat p z)
    (hp : Exchange P) (ha : Q (pick a)) : Aim Q (w - diff z) a E := by
  refine ⟨ha,fun b hb => ?_⟩
  rw [gainR_sub,gainR_sub,along,along,k.equal he hp ha hb]
  linarith [h.best b (k.old hb)]

theorem Aim.exact (h : Aim P w a 0) (k : Filter P Q p) (he : Flat p z)
    (hp : Exchange P) (ha : Q (pick a)) (hw : w = diff z) (hb : Q (pick b)) :
    Aim P w b 0 := by
  refine ⟨k.old hb,fun c hc => ?_⟩
  have h₁ : gainR w a = gainR w b := by rw [hw,along,along,k.equal he hp ha hb]
  rw [← h₁]
  exact h.best _ hc

theorem gainR_error (h : ∀ i, |w i - v i| ≤ E) (he : 0 ≤ E) (a b : Choice ι) :
    gainR w b - gainR w a ≤ gainR v b - gainR v a + Fintype.card ι * E := by
  unfold gainR gain
  rw [← sum_sub_distrib,← sum_sub_distrib,← nsmul_eq_mul,← card_univ,
    ← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hx := abs_le.mp (h i)
  cases ha : a i <;> cases hb : b i <;> simp [red,pick,ha,hb] <;> linarith

theorem gainR_close (h : ∀ i, |w i| ≤ E) (he : 0 ≤ E) (a b : Choice ι) :
    gainR w b - gainR w a ≤ Fintype.card ι * E := by
  have hm := gainR_error (v := 0) (by simpa using h : ∀ i, |w i - (0 : ι → ℝ) i| ≤ E) he a b
  have hz (c : Choice ι) : gainR 0 c = 0 :=
    sum_eq_zero fun i _ => by cases he : c i <;> simp [red,pick,he]
  simpa only [hz,sub_zero,zero_add] using hm

def cat (a : Choice ι) (c : Choice κ) : Choice (ι ⊕ κ) := Sum.elim a c
def left (a : Choice (ι ⊕ κ)) : Choice ι := a ∘ Sum.inl
def right (a : Choice (ι ⊕ κ)) : Choice κ := a ∘ Sum.inr

theorem pick_cat (a : Choice ι) (c : Choice κ) : pick (cat a c) = join (pick a) c := by
  funext i
  cases i <;> rfl

theorem cat_eq (a : Choice (ι ⊕ κ)) : cat (left a) (right a) = a := by
  funext i
  cases i <;> rfl

theorem gain_cat (w : ι ⊕ κ → ℝ) (a : Choice ι) (c : Choice κ) :
    gainR w (cat a c) = gainR (w ∘ Sum.inl) a + gainR (w ∘ Sum.inr) c := by
  rw [gainR,gain,Fintype.sum_sum_type]; rfl

theorem Aim.project {P : Rule (ι ⊕ κ)} {a : Choice (ι ⊕ κ)} {w : ι ⊕ κ → ℝ}
    (h : Aim P w a E) (hd : 0 ≤ D) (ho : ∀ j, |w (.inr j)| ≤ D) :
    Aim (WLMI.Flag.project P) (w ∘ Sum.inl) (left a) (E + Fintype.card κ * D) := by
  refine ⟨⟨right a,by rw [← pick_cat,cat_eq]; exact h.live⟩,?_⟩
  rintro b ⟨c,hc⟩
  rw [← pick_cat] at hc
  have hb := h.best (cat b c) hc
  rw [gain_cat,← cat_eq a,gain_cat] at hb
  linarith [gainR_close (w:=w ∘ Sum.inr) ho hd c (right a)]

end WLMI.Flag
end

/-!
# Price certificates at a reference transversal

The bounds distinguish the exchanges kept by a filtration from the ones
that it removes. The certificate has the exact prescribed color difference.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix LV
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {P Q R : Rule ι} {p q u z : Paint ι} {w : ι → ℝ}
  {a b : Choice ι} {E M D C : ℝ}

def Arc (P : Rule ι) (a : Choice ι) (i : ι) (e : Color ι) :=
  P (update (pick a) i e)

def slack (a : Choice ι) (z : Paint ι) (i : ι) (e : Color ι) := z (pick a i) - z e

structure Bonds (P Q : Rule ι) (a : Choice ι) (z : Paint ι) (E M : ℝ) : Prop where
  all : ∀ i e, Arc P a i e → -E ≤ slack a z i e
  gap : ∀ i e, Arc P a i e → ¬ Arc Q a i e → M ≤ slack a z i e

structure Steps (p : Paint ι) (D : ℝ) : Prop where
  lo : ∀ e, 0 ≤ p e
  hi : ∀ e, p e ≤ D
  sep : ∀ e f, p e < p f → p e + 1 ≤ p f

theorem Bonds.mono {U H : ℝ} (h : Bonds P Q a z E M) (hu : E ≤ U) (hh : H ≤ M) :
    Bonds P Q a z U H :=
  ⟨fun i e he => (neg_le_neg hu).trans (h.all i e he),
    fun i e he hn => hh.trans (h.gap i e he hn)⟩

theorem Filter.arc (h : Filter P Q p) (ha : Q (pick a)) (i : ι) (e : Color ι) :
    Arc Q a i e ↔ Arc P a i e ∧ p e = p (pick a i) := h.local_iff ha i e

theorem Bonds.flat (h : Flat p u) (k : Filter R P p) (ha : P (pick a))
    (hu : Bonds P Q a z E M) : Bonds P Q a (u+z) E M := by
  have he i e (hh : Arc P a i e) : slack a (u+z) i e = slack a z i e := by
    simp only [slack,Pi.add_apply,h _ _ ((k.arc ha i e).mp hh).2]
    ring
  exact ⟨fun i e hh => (hu.all i e hh).trans_eq (he i e hh).symm,
    fun i e hh hn => (hu.gap i e hh hn).trans_eq (he i e hh).symm⟩

/-- A column-price shift that restores honest dominance before lifting. -/
def polish (p z : Paint ι) (a : Choice ι) (C E B : ℝ) : Paint ι :=
  fun e => z e - C*p e + (if a e.1 = e.2 then E else 0) + B

def UniqueCols (P : Rule ι) := ∀ ⦃f⦄, P f → Injective f

theorem Bonds.polish_dom (hu : UniqueCols P) (h : Bonds P Q a z E M)
    (k : Filter P Q p) (ha : Q (pick a)) (hp : Steps p D)
    (hc : 0 ≤ C) (hm : C*D ≤ M) (he : 0 ≤ E) (B : ℝ) :
    Dom P (pick a) (polish p z a C E B) := by
  intro i e hx
  have ht := h.all i e hx
  unfold slack at ht
  have hv : z e - C*p e ≤ z (pick a i) - C*p (pick a i) + E := by
    by_cases hh : Arc Q a i e
    · rw [((k.arc ha _ _).mp hh).2]
      linarith
    · have hi := h.gap i e hx hh
      unfold slack at hi
      linarith [mul_le_mul_of_nonneg_left (hp.hi (pick a i)) hc,mul_nonneg hc (hp.lo e)]
  have hs : a (pick a i).1 = (pick a i).2 := rfl
  rw [polish,polish,ite_eq_left hs]
  by_cases hh : a e.1 = e.2
  · have h' : e = pick a e.1 := Prod.ext rfl hh.symm
    have heq : i = e.1 := by
      by_contra hn
      have hinj := hu hx
      apply hn
      apply hinj
      rw [update_self,update_of_ne (Ne.symm hn),← h']
    rw [← heq] at h'
    rw [h']
    simp [hs]
  · rw [ite_eq_right hh,add_zero]
    exact add_le_add_left hv _

theorem unique_law (A : Rep K ι) : UniqueCols (law A) := by
  intro f hf i j hij
  by_contra hn
  have hh : cols (chart A f) f i i = cols (chart A f) f i j := by
    rw [cols_apply,cols_apply,hij]
  rw [chart_cols hf] at hh
  simp [hn] at hh

theorem unique_project {P : Rule (ι ⊕ κ)} (hp : UniqueCols P) :
    UniqueCols (project P) := by
  rintro f ⟨c,hc⟩ i j hij
  exact Sum.inl.inj (hp hc (a₁:=Sum.inl i) (a₂:=Sum.inl j)
    (show join f c (.inl i) = join f c (.inl j) from congrArg inner hij))

theorem Steps.top_or (p : Paint ι) (H : Color ι → Prop) :
    top H p = 0 ∨ ∃ e, top H p = p e := by
  classical
  have h : top H p ∈ insert 0 ((univ.filter H).image p) := max'_mem _ _
  rcases mem_insert.mp h with h|h
  · exact .inl h
  obtain ⟨e,_,he⟩ := mem_image.mp h
  exact .inr ⟨e,he.symm⟩

def UnitSteps (p : Paint ι) (D : ℝ) : Prop := Steps p D ∧ ∀ e, 1 ≤ p e

theorem Steps.spread {P : Rule (ι ⊕ κ)} {f : Tuple ι} (h : UnitSteps p D) (hd : 0 ≤ D) :
    Steps (Flag.spread p (levels P f p)) D := by
  let u := Flag.spread p (levels P f p)
  have hh (e) : u e = 0 ∨ ∃ i, u e = p i := by
    obtain ⟨i,b⟩ := e
    cases i with
    | inl i => exact .inr ⟨(i,b),rfl⟩
    | inr j => exact top_or _ _
  change Steps u D
  constructor
  · intro e
    rcases hh e with he|⟨i,hi⟩
    · exact he.ge
    · rw [hi]; exact h.1.lo i
  · intro e
    rcases hh e with he|⟨i,hi⟩
    · rw [he]; exact hd
    · rw [hi]; exact h.1.hi i
  · intro e g hg
    rcases hh e with he|⟨i,hi⟩ <;> rcases hh g with he'|⟨j,hj⟩
    · linarith
    · linarith [h.2 j]
    · linarith [h.2 i]
    · rw [hi,hj] at hg ⊢; exact h.1.sep i j hg

theorem Reliable.dom_completion {A : Rep K (ι ⊕ κ)} {x : κ → K}
    {f : Tuple ι} (hr : Reliable A f x) (hu : Dom (project (law A)) f p)
    (hp : ∀ e, 0 ≤ p e) {c : Choice κ} (hc : law A (join f c)) :
    Dom (law A) (join f c) (spread p (levels (law A) f p)) :=
  (hr.filter hu hp).dom ⟨hc,gain_join _ _ _ _⟩

end WLMI.Flag
end
