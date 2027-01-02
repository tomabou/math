import NR53.TieLabReviewPaced
import NR53.TieLabWindow

/-! Visit both physical legs once per original pair; raise their stored fees on a changed mark. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h d k : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {S : Selection r} {book : Layout p S n} {v : Addr} {X : Tableau F}
  {L : Prices r h} {c : Fin p → ℤ} {J Z Y V : Selection p}
  {α β : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {i j : Fin p} {x : Fin n} {b : Bool}

section

abbrev Input := Addr × Mem Bool × Mem Bool × Mem ℤ
abbrev Lines := Mem ℕ × Mem ℕ × Mem ℤ

namespace Input
variable (a : Input)

abbrev tip := a.1.1
abbrev tail (i : ℕ) := a.1.2.1 (a.tip i)
abbrev old := a.2.1
abbrev next := a.2.2.1
abbrev fees := a.2.2.2

def inc (i : ℕ) : ℤ := if a.old i ^^ a.next i then 4 else 0

def set (i : ℕ) (u : Lines) : Lines :=
  let x := a.tip i
  let y := a.tail i
  (store (store u.1 x y) y y,store (store u.2.1 x y) y x,
    store (store u.2.2 x (a.fees x+a.inc i)) y (a.fees y+a.inc i))

def fill := scan ((fun _ => 0),(fun _ => 0),a.fees) a.set

def read (u : Lines) (i : ℕ) := (u.1 i,u.2.1 i,u.2.2 i)

theorem plain (u : Lines) (i t : ℕ) (h : t ≠ a.tip i) (g : t ≠ a.tail i) :
    read (a.set i u) t = read u t := by
  simp only [read,set,store_other _ _ g,store_other _ _ h]

end Input

end

/-! The address and partner entries survive all later writes by injectivity. -/
section
variable {a : Input}

theorem separate (book : Layout p S n) (i : Fin p) :
    (book.leg (i,false)).val ≠ (book.leg (i,true)).val := by
  intro h
  have d := congrArg Prod.snd (book.pair (Fin.ext h))
  exact Bool.false_ne_true d

theorem distinct (book : Layout p S n) (t : i ≠ j) (b d : Bool) :
    (book.leg (i,b)).val ≠ (book.leg (j,d)).val :=
  fun g => t (congrArg Prod.fst (book.pair (Fin.ext g)))

theorem filled (g : Names book a.1) (u : i.val < k) (z : k ≤ p) (b : Bool) :
    Input.read (a.fill k) (book.leg (i,b)).val =
      ((book.leg (i,true)).val,(book.leg (i,!b)).val,
        a.fees (book.leg (i,b)).val + a.inc i.val) := by
  induction k,u using Nat.le_induction with
  | base =>
    change Input.read (a.set i.val (a.fill i.val)) _ = _
    have t : a.tip i.val = (book.leg (i,false)).val := g.tip i
    have l : a.tail i.val = (book.leg (i,true)).val := g.other i
    cases b <;> simp only [Input.read,Input.set,t,l,Bool.not_false,Bool.not_true,
      store_other _ _ (separate book i),store_same]
  | succ k h ih =>
    let j : Fin p := ⟨k,z⟩
    have d : i ≠ j := fun e => (show i.val ≠ j.val from Nat.ne_of_lt h) (congrArg Fin.val e)
    have t : a.tip k = (book.leg (j,false)).val := g.tip j
    have l : a.tail k = (book.leg (j,true)).val := g.other j
    refine (a.plain _ k _ ?_ ?_).trans (ih (Nat.le_of_succ_le z))
    · rw [t];exact distinct book d _ _
    rw [l];exact distinct book d _ _

theorem named (g : Names book a.1) :
    LegNames book (a.fill p).1 (a.fill p).2.1 := by
  constructor
  · intro i b
    exact congrArg Prod.fst (filled g i.isLt le_rfl b)
  intro i b
  exact congrArg (fun z => z.2.1) (filled g i.isLt le_rfl b)

/-! Only physical legs change during the simultaneous upward fee adjustment. -/
theorem on_leg (g : Names book a.1) (i : Fin p) (b : Bool) :
    (a.fill p).2.2 (book.leg (i,b)).val = a.fees (book.leg (i,b)).val + a.inc i.val :=
  congrArg (fun z => z.2.2) (filled g i.isLt le_rfl b)

theorem off_legs (g : Names book a.1) (u : x ∉ Set.range book.leg) (z : k ≤ p) :
    (a.fill k).2.2 x.val = a.fees x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin p := ⟨k,z⟩
    have t : a.tip k = (book.leg (i,false)).val := g.tip i
    have l : a.tail k = (book.leg (i,true)).val := g.other i
    have d : x.val ≠ a.tip k := fun h => u ⟨(i,false),Fin.ext (t.symm.trans h.symm)⟩
    have e : x.val ≠ a.tail k := fun h => u ⟨(i,true),Fin.ext (l.symm.trans h.symm)⟩
    exact (congrArg (fun z => z.2.2) (a.plain (a.fill k) k _ d e)).trans
      (ih (Nat.le_of_succ_le z))

theorem rise (g : Names book a.1) (x : Fin n) :
    a.fees x.val ≤ (a.fill p).2.2 x.val := by
  by_cases h : x ∈ Set.range book.leg
  · obtain ⟨⟨i,b⟩,rfl⟩ := h
    rw [on_leg g]
    exact le_add_of_nonneg_right (by unfold Input.inc;split <;> decide)
  exact (off_legs g h le_rfl).symm.le

end

/-! The same two-write scan runs in linear time in the number of original pairs. -/
theorem paid_fill (a : ι → Input) (p : ι → ℕ) (t : Budget T)
    (b : ∀ i, (p i:ℝ) ≤ T i) :
    Paid F (fun i => (a i,p i)) (fun i => (a i).fill (p i)) T := by
  have z := Fixed.var (F:=F) (X:=Input × ℕ)
  have g := Fixed.var (F:=F) (X:=((Input × ℕ) × ℕ) × Lines)
  have u := g.fst.fst.fst
  have x := u.fst.fst.get g.fst.snd
  have y := u.fst.snd.fst.get x
  have d := ((u.snd.fst.get g.fst.snd).xor
    (u.snd.snd.fst.get g.fst.snd)).branch (.int 4) (.int 0)
  have l := ((g.snd.fst.put x y).put y y)
  have m := ((g.snd.snd.fst.put x y).put y x)
  have v := u.snd.snd.snd
  have q := (g.snd.snd.snd.put x ((v.get x).plus d)).put y ((v.get y).plus d)
  have s := (Fixed.num 0).empty.pair ((Fixed.num 0).empty.pair z.fst.snd.snd.snd)
  exact z.snd.payScan s (l.pair (m.pair q)) _ t b

/-! The selected and unselected cases both require four units on each changed leg. -/
section
variable {a : Input}
open Substitute.Pool

theorem fee_shift (o : Observe J Z Y) (c : Fin p → ℤ) (i : Fin p) :
    pairFee J (markedCost c Y) i =
      pairFee J (markedCost c Z) i + if i ∈ Z ∆ Y then 8 else 0 := by
  have y : i ∈ Y → i ∉ Z → i ∈ J := fun a b => o.1 (mem_sdiff.mpr ⟨a,b⟩)
  have z : i ∈ Z → i ∉ Y → i ∉ J := fun a b =>
    disjoint_left.mp o.2 (mem_sdiff.mpr ⟨a,b⟩)
  by_cases j : i ∈ J <;> by_cases l : i ∈ Z <;> by_cases q : i ∈ Y <;>
    simp [pairFee,markedCost,workCost,mark,mem_symmDiff,j,l,q] at y z ⊢ <;> omega

theorem change_bit (a : Input) (i : Fin p) :
    a.inc i.val + a.inc i.val =
      if i ∈ chosen p a.old ∆ chosen p a.next then 8 else 0 := by
  simp only [mem_symmDiff,chosen_iff,Input.inc]
  cases a.old i.val <;> cases a.next i.val <;> decide

theorem adjusted (g : Names book a.1)
    (o : Observe J (chosen p a.old) (chosen p a.next))
    (w : Rates book J (markedCost c (chosen p a.old)) L (fun x => a.fees x.val)) :
    Rates book J (markedCost c (chosen p a.next)) L (fun x => (a.fill p).2.2 x.val) := by
  constructor
  · intro i
    have v := w.pair i
    rw [on_leg g,on_leg g,fee_shift o,← change_bit a i]
    omega
  intro i
  have d : book.unit i ∉ Set.range book.leg := by
    rintro ⟨u,h⟩
    exact book.apart _ _ h
  exact (off_legs g d le_rfl).trans (w.solo i)

/-! Every changed axis belongs to a real pair visible at this observation. -/
theorem changed_leg (g : Names book a.1)
    (q : a.fees x.val ≠ (a.fill p).2.2 x.val) :
    ∃ i ∈ chosen p a.old ∆ chosen p a.next, ∃ b, x = book.leg (i,b) := by
  have z : x ∈ Set.range book.leg := by
    by_contra h
    exact q (off_legs g h le_rfl).symm
  obtain ⟨⟨i,b⟩,rfl⟩ := z
  refine ⟨i,?_,b,rfl⟩
  by_contra u
  have d := change_bit a i
  rw [ite_eq_right u] at d
  rw [on_leg g] at q
  omega

theorem visible_change (q : chosen p a.next = align J (chosen p a.old) V)
    (g : Names book a.1) (u : a.fees x.val ≠ (a.fill p).2.2 x.val) :
    ∃ i ∈ V, ∃ b, x = book.leg (i,b) := by
  obtain ⟨i,m,v⟩ := changed_leg g u
  refine ⟨i,?_,v⟩
  rw [q] at m
  simp only [mem_symmDiff,align,mem_union,mem_sdiff,mem_inter] at m
  tauto

end

/-! Collect the ordinary board, owner labels, real addresses and compressed archive in a numerical request. -/
section
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {A : Mat F r p} {l : Answer} {w : Fin p → ℤ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F} {δ : ℝ} {E : ℕ}

section

abbrev Batch (F : Type) :=
  ((ℕ × ℕ) × ℕ × ℕ) × (Input × Mem ℕ) × Flip.Board F × Replace.Packet F × Fast.Ranges
abbrev Done (F : Type) := Tableau F × Splice.Strip F

namespace Batch
variable (B : Batch F)

abbrev width := B.1.1.1
abbrev rows := B.1.1.2
abbrev pairs := B.1.2.1
abbrev cap := B.1.2.2
abbrev input := B.2.1.1
abbrev heads := B.2.1.2
abbrev raw := B.2.2.1
abbrev tape := B.2.2.2.1
abbrev runs := B.2.2.2.2
abbrev start := (B.raw,B.input.fees)
abbrev lines := B.input.fill B.pairs

def run : Review.Data F :=
  (((emptyPage B.width B.rows B.lines.1 B.input.fees B.tape,B.runs),B.raw),
    (B.heads,B.lines.2.1),B.lines.2.2,B.cap)

def done (solver : Sparse.Input F → Sparse.Stage F) : Done F :=
  let y := Review.output solver B.run
  ((Forest.board B.raw y.2.2,y.2.1),y.1)

def newCost (p : ℕ) (c : Fin p → ℤ) := markedCost c (chosen p B.input.next)
def oldCost (p : ℕ) (c : Fin p → ℤ) := markedCost c (chosen p B.input.old)

end Batch

structure Valid (B : Batch F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (q : Fin n → ℤ) (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h)
    (J V : Selection p) (l : Answer) : Prop where
  size : B.width = n
  count : B.pairs = p
  holds : Holds A (B.oldCost p c) L J S book B.rows B.input.1 l B.start
  twin : Twin book (shades n B.start)
  archive : Archived book α q B.start true B.tape
  directory : Directory n B.raw.2.1 B.run.file B.runs
  tags : Tags α B.heads
  adjust : chosen p B.input.next = align J (chosen p B.input.old) V
  limit : ∀ i ∈ V, ∀ b : Bool,
    (heightSet n (members n B.heads (B.heads (book.leg (i,b)).val)) B.raw.2.1).card ≤ B.cap

end

/-! The numerical request obeys the revised toll constraints and changes only bounded components. -/
section
variable {B : Batch F}

namespace Valid
variable (t : Valid B book α q A c L J V l)

section

include t

theorem labels : LegNames book B.run.file.root B.run.mates := by
  change LegNames book (B.input.fill B.pairs).1 (B.input.fill B.pairs).2.1
  rw [t.count]
  exact named t.holds.names

theorem rates : Rates book J (B.newCost p c) L (B.run.start n) := by
  have u : Observe J (chosen p B.input.old) (chosen p B.input.next) := by
    rw [t.adjust]
    exact observe_align ..
  change Rates _ _ _ _ (fun i => (B.input.fill B.pairs).2.2 i.val)
  rw [t.count]
  exact adjusted t.holds.names u t.holds.cost

theorem raised (i : Fin n) : B.start.2 i.val ≤ B.run.start n i := by
  change B.input.fees i.val ≤ (B.input.fill B.pairs).2.2 i.val
  rw [t.count]
  exact rise t.holds.names i

theorem same (i : Fin n) (h : i ∉ α.zone) :
    B.start.2 i.val = B.run.start n i := by
  change B.input.fees i.val = (B.input.fill B.pairs).2.2 i.val
  rw [t.count]
  rw [t.archive.sites.zone] at h
  exact (off_legs t.holds.names h le_rfl).symm

theorem visible (i : Fin n) (h : B.run.old n i ≠ B.run.start n i) :
    (heightSet n (members n B.heads (B.heads i.val)) B.raw.2.1).card ≤ B.cap := by
  change B.input.fees i.val ≠ (B.input.fill B.pairs).2.2 i.val at h
  rw [t.count] at h
  obtain ⟨j,u,b,rfl⟩ := visible_change t.adjust t.holds.names h
  exact t.limit j u b

end

/-! Supply the compressed local solver with its actual archive, raw form and colors. -/
section

include t

theorem direct : Flip.Encodes B.raw (readable n B.start) (fun i => B.raw.2.1 i.val) := by
  obtain ⟨C,side,_,u,_⟩ := t.holds.form
  have h : (fun i : Fin n => B.raw.2.1 i.val) = side := funext u.color
  rw [h,same_board u]
  exact u

theorem prepared [NeZero n] :
    Review.Prepared B.run book α (readable n B.start) (fun i => B.raw.2.1 i.val) := by
  refine ⟨t.directory,t.tags,t.archive.sites,t.archive.length,?_,t.direct,t.twin,t.labels,
    ⟨h,J,B.newCost p c,L,t.rates⟩,t.raised,t.visible⟩
  obtain ⟨Y,R,O,g,_,b,e⟩ := t.archive.stored
  have v := rawAt g.taped.built (O:=O) b
  rw [e] at v
  exact ⟨q,Y,R,g,v⟩

theorem rowCount [NeZero n] : Forest.rowCount B.raw = B.rows := by
  obtain ⟨_,_,_,u,y⟩ := t.holds.form
  exact (rowCount_eq u).trans y

theorem rows : B.run.rows = B.rows := by
  obtain ⟨_,_,_,u,y⟩ := t.holds.form
  change (Bands.rowSet B.width B.raw.2.1).card = B.rows
  rw [t.size,← y,Fintype.card_subtype]
  apply congrArg Finset.card
  ext i
  simp only [Bands.rowSet,mem_filter,mem_univ,true_and]
  rw [show B.raw.2.1 i.val = _ from u.color i]

end

end Valid

/-! Reassemble the physical basis, marks, foliage prices and per-axis span guarantees. -/
section
open Phys.Reader.Collect.ByOwner

structure Finished (B : Batch F) (book : Layout p S n) (A : Mat F r p) (c : Fin p → ℤ)
    (L : Prices r h) (J : Selection p) (l : Answer) (y : Done F) : Prop where
  holds : Holds A (B.newCost p c) L J S book B.rows B.input.1 l y.1
  archive : ∃ β Q, Archived book β Q y.1 true y.2.1
  span : ∀ i : Fin n, spanAt y.2.1 i.val ≤ spanAt B.tape i.val
  tint : y.1.1.2.1 = B.raw.2.1
  twins : Twin book (shades n y.1)
  sound : Splice.Sound n y.2
  count : y.2.1.1 ≤ 10*n
  pages : y.2.2.1.1 ≤ 6*B.rows

theorem Valid.finished [NeZero n] (t : Valid B book α q A c L J V l)
    (issuer : Issuer F) (g : Solves solver) :
    Finished B book A c L J l (B.done solver) := by
  have u := t.prepared
  have m := u.maps (solver:=solver)
  have v := Partitioned.archived (X₀:=B.start) (κ:=B.tape)
    (fees:=(Review.output solver B.run).2.1) (u.partitioned issuer g) issuer g
    m.1 m.2.1 m.2.2 t.archive t.holds t.twin t.raised t.rates
    (fun i h => ⟨t.same i h,u.free issuer g i h⟩)
  have w := u.bounds issuer g
  rw [t.rows,u.width] at w
  refine ⟨v.1,v.2.1,?_,rfl,t.twin,u.sound issuer g,w.1,w.2⟩
  intro i
  exact Int.ofNat_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans (v.2.2 i))

end

end

end

end NR53.Branched.Rescan.Renew.Raise
