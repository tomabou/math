import NR53.BookOrigin

/-! One entry format for an active page and for the empty root. The time allowance covers the scan that distinguishes them. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
universe u
variable {z : Region} {C : Return F → Prop}

section

inductive Call (F : Type) [Field F] [DecidableEq F] :
    Argument F → Region → (Return F → Prop) → Prop
  | page {J : Type u} (w : Directory F J)
      (b : ∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i))
      (h : ∀ i, Origin w i) (i : J) (direct : w.raw i = w.arg i) : Call F (w.arg i) (w.zone i) (w.claim i)
  | idle (a : Argument F) (z : Region) (l : size a ≤ z.N) (e : root a = true)
      (f : ∀ i < size a, (sheet a).used i = false)
      {H : Type} {S : Set H} {π σ : Fin (size a) → ℤ}
      {A : Form F (Fin (size a) → F)} {cost : Fin (count a) → ℤ}
      {Q : H → Tagged F (Fin (size a)) (Fin (count a))} :
      Call F a z (Groups.Result Q S ∅ π σ A cost)

theorem Call.bound (h : Call.{u} F a z C) : size a ≤ z.N := by
  cases h with
  | page w b v i _ => exact (b i).quota.choose_spec.bound
  | idle _ _ l _ _ => exact l

theorem Call.small (h : Call.{u} F a z C) (v : enter a = false) : C (blank F) := by
  cases h with
  | page w b g i _ => rw [(g i).live] at v; contradiction
  | idle => exact empty_result

omit [Field F] [DecidableEq F] in
theorem target_ge (h : 0 < δ) (z : Region) : (z.N:ℝ) ≤ target δ z.m z.N := by
  exact (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr z.shape.one)).trans
    (target_area h z.shape.one)

end

/-! Run one uniform program, even for empty roots. All branches are charged on the same execution that produces the named witness. -/
theorem solve (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ (p : Code F (Argument F) (Return F)) (K : ℕ),
      ∀ (a : Argument F) (z : Region) (C : Return F → Prop), Call.{u} F a z C →
        ∃! y : Return F × ℕ, Returns p a y.1 y.2 ∧ C y.1 ∧
          (y.2:ℝ) ≤ K * target δ z.m z.N := by
  obtain ⟨p,k,r⟩ := recovery.{u} F e
  obtain ⟨t,h,q⟩ := paid_enter (F:=F)
  have b : Fixed F (fun _ : Argument F => blank F) :=
    (Fixed.lit 0).pair (((Fixed.lit 0).empty).pair (Fixed.bit false).empty)
  obtain ⟨l,s,g⟩ := b
  have active (a : Argument F) (z : Region) (C : Return F → Prop)
      (x : Call.{u} F a z C) (v : enter a = true) :
      C (p.run a).1 ∧ ((p.run a).2:ℝ) ≤ k * target δ z.m z.N := by
    cases x with
    | page w d o i direct =>
      obtain ⟨y,⟨a,b,c⟩,_⟩ := r _ w d o i
      unfold Returns at a
      rw [direct] at a
      rw [a];exact ⟨b,c⟩
    | idle a z _ l f =>
      rw [enter,l,Bool.not_true,Bool.false_or,flagged_iff] at v
      obtain ⟨i,m,y⟩ := v
      rw [f i m] at y
      contradiction
  refine ⟨.branch t p s,2*h+1+k+l,fun a z C x =>
    ⟨(Code.branch t p s).run a,⟨rfl,?_⟩,fun _ d => d.1.symm⟩⟩
  have m := x.bound
  have u : 1 ≤ target δ z.m z.N := target_one e z.shape.one (z.shape.one.trans_le z.shape.le)
  have f := (q a).2
  have w : (size a:ℝ) ≤ target δ z.m z.N := (Nat.cast_le.mpr m).trans (target_ge e _)
  have y : ((t.run a).2:ℝ) ≤ 2*h * target δ z.m z.N := by
    apply f.trans
    nlinarith
  have n : 0 ≤ target δ z.m z.N := by linarith
  simp only [Code.run,(q a).1]
  split
  · obtain ⟨v,d⟩ := active _ _ _ x ‹_›
    refine ⟨v,?_⟩
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) n]
  · have i : enter a = false := by simpa using ‹¬ enter a = true›
    refine ⟨by rw [(g a).1];exact x.small i,?_⟩
    push_cast
    nlinarith [(Nat.cast_le.mpr (g a).2 : ((s.run a).2:ℝ) ≤ l),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) n]

end

/-! Overlay an ordinary answer on the root page in one scan of its physical axes. The second mask is complemented only for singleton positions. -/
section
open Ordinary
variable {y : Answer}

omit [Field F] [DecidableEq F]

def flag (y : Answer) (s : Selector) :=
  if s.1 = 1 then y.1 s.2 else if s.1 = 2 then !y.2 s.2 else false

def patch (c : Card) (v : Bool) : Card := ((v,c.1.2),c.2)

def fill (a : Argument F) (y : Answer) : Deck :=
  (size a,tab ((sheet a).2 0) (size a)
    (fun i => patch ((sheet a).2 i) (flag y (selector a i))))

def fed (a : Argument F) (y : Answer) : Page F :=
  ((page a).1,input a,(page a).2.2.1,fill a y,fun _ => (0,0),link a)

def feed (a : Argument F) (y : Answer) : Argument F :=
  ((a.1.1,a.1.2.1,store a.1.2.2 a.1.2.1.2.1 (fed a y)),a.2)

theorem page_feed : page (feed a y) = fed a y := store_same _ _ _

theorem size_feed : size (feed a y) = size a := by rw [size,page_feed];rfl
theorem input_feed : input (feed a y) = input a := by rw [input,page_feed];rfl
theorem sheet_feed : sheet (feed a y) = fill a y := by rw [sheet,page_feed];rfl
theorem link_feed : link (feed a y) = link a := by rw [link,page_feed];rfl
theorem root_feed : root (feed a y) = root a := by rw [root,page_feed];rfl
theorem selector_feed (i) : (selector (feed a y) i).1 = 0 := by rw [selector,page_feed];rfl

theorem read_fill {i} (h : i < size a) :
    (fill a y).2 i = patch ((sheet a).2 i) (flag y (selector a i)) := by
  simp only [fill,tab_in _ _ h]

theorem use_fill {i} (h : i < size a) :
    (fill a y).used i = flag y (selector a i) := by rw [Deck.used,read_fill h];rfl

theorem data_fill {i} (h : i < size a) :
    (fill a y).row i = (sheet a).row i ∧ (fill a y).flex i = (sheet a).flex i ∧
    (fill a y).owner i = (sheet a).owner i ∧ (fill a y).grade i = (sheet a).grade i ∧
    (fill a y).bypass i = (sheet a).bypass i ∧ (fill a y).num i = (sheet a).num i := by
  unfold Deck.row Deck.flex Deck.owner Deck.grade Deck.bypass Deck.num
  rw [read_fill h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end

/-! The top page needs no handle for a virtual witness. The ordinary mask supplies its support, and a completely empty minor is accepted without a recursive call. -/
section
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
universe u
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ} {T : Finset U}
  {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {Z : Finset (Fin (size a))} {B : H → Set (Fin (count a))}
  {A : Form F (Fin (size a) → F)} {cost : Fin (count a) → ℤ} {z : Region}

def Lower (a : Argument F) (z : Region) {D : Skew.Family F (Fin (size a)) U}
    (R : Hubs D H) (S : Set H) (π σ : Fin (size a) → ℤ)
    (Q : H → Tagged F (Fin (size a)) (Fin (count a))) (C : Return F → Prop) :=
  ∃ (J : Type u) (w : Directory F J) (i : J), w.arg i = a ∧ w.raw i = a ∧ w.zone i = z ∧
    w.claim i = C ∧ (∀ j, Budgeted (w.arg j) (w.zone j) (w.ref j)) ∧
    (∀ j, j ≠ i → Origin w j) ∧ Edges w a (w.zone i) (w.ref i) R S π σ Q

theorem outer (h : RootFit (sheet a) R S Z T (input a).data)
    (t : Typed (sheet a) R S π σ)
    (e : root a = true) (q : ∀ i < size a, (selector a i).1 = 0)
    (p : Groups.Prices R S π σ A Q cost B)
    (l : Lower.{u} a z R S π σ Q (Groups.Result Q S Z π σ A cost)) :
    Call.{u} F a z (Groups.Result Q S Z π σ A cost) := by
  classical
  obtain ⟨J,w,i,r,s,b,c,d,g,n⟩ := l
  subst a z
  cases isEmpty_or_nonempty (Main Z ↥T) with
  | inl v =>
    have f : Z = ∅ := eq_empty_of_forall_notMem (fun j y => v.false (.inl ⟨j,y⟩))
    rw [f]
    refine Call.idle _ _ (d i).quota.choose_spec.bound e ?_
    intro k u
    rw [← Bool.not_eq_true]
    intro m
    obtain ⟨x,_⟩ := (h.used ⟨k,u⟩).mp m
    exact v.false x
  | inr v =>
    rw [← c]
    refine Call.page w d (fun j => ?_) i s
    by_cases y : j = i
    · subst j; exact Origin.root h t e q p n c
    · exact g j y

/-! Extend the proof directory by one root after receiving the ordinary answer. No answer-dependent premise is needed of the lower pages. -/
section
variable {w : Directory F J} {l : Argument F} {z₀ : Region} {ref : ℕ → Option z₀.H}
  {C : Return F → Prop}

def Directory.add (w : Directory F J) (a : Argument F) (z : Region)
    (r : ℕ → Option z.H) (C : Return F → Prop) : Directory F (Option J) where
  raw := fun j => Option.elim j a w.raw
  zone := fun j => Option.elim j z w.zone
  ref
    | none => r
    | some j => w.ref j
  claim := fun j => Option.elim j C w.claim

omit [DecidableEq F] in
theorem Edges.add {f : ℕ → Option z.H} (h : Edges w a z f R S π σ Q) :
    Edges (w.add l z₀ ref C) a z f R S π σ Q := by
  refine ⟨h.odd,fun i t => ?_⟩
  have k := h.nodes i t
  generalize f (R.tip i).val = o at k ⊢
  cases o
  · exact k
  refine ⟨k.1,fun v q => ?_⟩
  obtain ⟨j,b⟩ := k.2 v q
  exact ⟨some j,b⟩

omit [DecidableEq F] in
theorem Selected.add {f : ℕ → Option z.H} {d : Fin (size a) → F}
    (h : Selected w a z f R S π σ Q d) : Selected (w.add l z₀ ref C) a z f R S π σ Q d := by
  refine ⟨h.odd,fun T t u i g => ?_⟩
  have k := h.nodes T t u i g
  unfold Handles at k ⊢
  generalize f (R.tip i).val = o at k ⊢
  cases o
  · exact k
  refine ⟨k.1,fun v q => ?_⟩
  obtain ⟨j,b⟩ := k.2 v q
  exact ⟨some j,b⟩

theorem Origin.add {i : J} (h : Origin w i) : Origin (w.add l z₀ ref C) (some i) := by
  cases h with
  | sub h t e m q b k p r => exact Origin.sub h t e m q b k.add p r
  | @root U H D R S π σ T Q Z B A cost nz h t e q p k r =>
    exact @Origin.root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nz h t e q p k.add r

theorem lower {J : Type u} {w : Directory F J} {f : ℕ → Option z.H}
    (k : root a = true) (b : Budgeted a z f) (t : ∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i))
    (h : ∀ i, Origin w i) (e : Edges w a z f R S π σ Q) :
    Lower.{u} a z R S π σ Q C := by
  refine ⟨_,w.add a z f C,none,arrive_root k,rfl,rfl,rfl,?_,?_,e.add⟩
  · rintro (_|i)
    · change Budgeted (arrive a) z f
      rwa [arrive_root k]
    · exact t i
  · rintro (_|i) y
    · exact (y rfl).elim
    · exact (h i).add

end

end

/-! Only the updated flags are copied. The existing root rectangle and all lower pages are shared by reference. -/
section
open Ordinary
variable {y : Answer} {X : Type}

theorem fixed_flag {m : X → Answer} {c : X → Selector} (h : Fixed F m) (p : Fixed F c) :
    Fixed F (fun i => flag (m i) (c i)) :=
  (p.fst.eq (.num 1)).by_test (h.fst.get p.snd)
    ((p.fst.eq (.num 2)).by_test (h.snd.get p.snd).neg (.bit false))

theorem fixed_card {h : X → Argument F} {m : X → Answer} {k : X → ℕ}
    (p : Fixed F h) (v : Fixed F m) (t : Fixed F k) :
    Fixed F (fun i => patch ((sheet (h i)).2 (k i)) (flag (m i) (selector (h i) (k i)))) := by
  have u := (fixed_sheet p).snd.get t
  exact ((fixed_flag v ((fixed_page p).snd.snd.snd.snd.fst.get t)).pair u.fst.snd).pair u.snd

theorem fixed_fed {h : X → Argument F} {m : X → Mem Card} (p : Fixed F h) (j : Fixed F m) :
    Fixed F (fun i => ((page (h i)).1,input (h i),(page (h i)).2.2.1,
      (size (h i),m i),((fun _ : ℕ => (0,0)) : Mem Selector),link (h i))) := by
  have v := fixed_page p
  exact v.fst.pair (v.snd.fst.pair (v.snd.snd.fst.pair (((fixed_size p).pair j).pair
    ((((Fixed.num 0).pair (.num 0)).empty).pair v.snd.snd.snd.snd.snd))))

abbrev Pair (F : Type) := Argument F × Answer
def prepared (z : Pair F) := feed z.1 z.2

theorem paid_feed : Paid F (fun z : Pair F => z) prepared (fun z => (size z.1:ℝ)+1) := by
  have h : Budget (fun z : Pair F => (size z.1:ℝ)+1) := fun _ => by simp
  have f : Fixed F (fun z : Pair F => z.1) := Fixed.left
  have t := (fixed_size f).payTab ((fixed_sheet f).snd.get (.num 0))
    (fixed_card Fixed.left.fst Fixed.left.snd Fixed.right) (fun z : Pair F => z)
    h (fun _ => by simp)
  have u : Fixed F (fun z : Pair F × Mem Card => z.1.1) := Fixed.left.fst
  exact (Paid.input.pair t).thenFixed
    ((u.fst.fst.pair (u.fst.snd.fst.pair
      (u.fst.snd.snd.put u.fst.snd.fst.snd.fst (fixed_fed u Fixed.right)))).pair u.snd) h

end

end Book

end NR53.Recovery
