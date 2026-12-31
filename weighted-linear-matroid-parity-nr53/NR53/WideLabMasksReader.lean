import NR53.WideLabAgendaImages
import NR53.WideLabAgendaCounts
import NR53.Amortized

/-! A monotone interval is stored as one first occurrence address per coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

section

abbrev Sheet := (ℕ × ℕ) × Table × Grid ℕ
namespace Sheet
variable (z : Sheet)
abbrev count := z.1.1
abbrev span := z.1.2
abbrev plan := z.2.1
abbrev atCell := z.2.2
def total := z.plan.1 * z.span
def key (j : ℕ) :=
  let k := j / z.span
  let o := z.atCell k (j % z.span)
  if o < pt z.plan (k+1) then o else z.count
def bags := preimages z.key z.total
def marks := Pack.pinSet (Pack.tips z.plan)
def mask (k o i : ℕ) := decide (i < z.span) && decide (z.atCell k i ≤ o)
end Sheet

structure Correct (z : Sheet) : Prop where
  blocks : Blocks z.count (fun _ => 0) z.plan
  enter : ∀ k < z.plan.1, ∀ i < z.span,
    pt z.plan k ≤ z.atCell k i ∧ z.atCell k i ≤ pt z.plan (k+1)

variable {z : Sheet}
theorem list_key (f : Mem ℕ) (n t : ℕ) :
    (preimages f n t).1 = ((range n).filter (fun j => f j = t)).card := by
  rw [preimages_eq]
  have e := Pack.parts_count n (fun i => decide (f i = t))
  simpa only [Pack.parts,Pack.final,Pack.marks,decide_eq_true_eq] using e

theorem total_keys (f : Mem ℕ) (n m : ℕ) :
    ∑ i ∈ range m, (preimages f n i).1 ≤ n := by
  simp_rw [list_key]
  have y : Set.PairwiseDisjoint (range m) (fun i => (range n).filter (fun j => f j = i)) := by
    intro i _ j _ p
    exact disjoint_left.mpr (fun k a b => p ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  rw [← card_biUnion y]
  exact (card_le_card (show (range m).biUnion (fun i => (range n).filter (fun j => f j = i))
      ⊆ range n by
    intro j t
    obtain ⟨_,_,u⟩ := mem_biUnion.mp t
    exact (mem_filter.mp u).1)).trans_eq (card_range _)

theorem same_block (g : Blocks n f d) (k₀ : k < d.1) (j₀ : j < d.1)
    (a : pt d k ≤ o) (b : o < pt d (k+1))
    (y : pt d j ≤ o) (w : o < pt d (j+1)) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact ((g.mono h j₀.le).trans y).not_gt b |>.elim
  · exact h
  exact ((g.mono h k₀.le).trans a).not_gt w |>.elim

end

/-! Each useful event appears in its bucket, while an absent coordinate is placed in a separate terminal bucket. -/
section
variable {z : Sheet}

theorem key_sound (v : Correct z) (h : k < z.plan.1)
    (a : pt z.plan k ≤ o) (b : o < pt z.plan (k+1)) :
    (∃ j < z.total, z.key j = o ∧ j % z.span = i) ↔ i < z.span ∧ z.atCell k i = o := by
  constructor
  · rintro ⟨j,q,c,rfl⟩
    have d : 0 < z.span := Nat.pos_of_ne_zero (fun t => by simp [Sheet.total,t] at q)
    have m := (Nat.div_lt_iff_lt_mul d).mpr q
    have n := Nat.mod_lt j d
    simp only [Sheet.key] at c
    split at c
    next u =>
      have r := same_block v.blocks h m a b
        ((v.enter _ m _ n).1.trans_eq c) (c.symm.trans_lt u)
      exact ⟨n,r.symm ▸ c⟩
    next => exact ((b.trans_le (v.blocks.upper h)).ne c.symm).elim
  rintro ⟨n,c⟩
  have d := Nat.zero_lt_of_lt n
  let j := i + z.span*k
  have u : j / z.span = k := by
    rw [show j = i + z.span*k from rfl,Nat.add_mul_div_left _ _ d,
      Nat.div_eq_of_lt n,zero_add]
  have t : j % z.span = i := by simp [j,Nat.mod_eq_of_lt n]
  refine ⟨j,(Nat.div_lt_iff_lt_mul d).mp (u.trans_lt h),?_,t⟩
  rw [Sheet.key]
  simp only [u,t,c,ite_eq_left b]

def insertAll (m : ℕ) (w : Ids) (g : Mem Bool) :=
  scan g (fun j b => store b (w.2 j % m) true)

theorem inserted (m : ℕ) (w : Ids) (g : Mem Bool) (t i : ℕ) :
    insertAll m w g t i = true ↔ g i = true ∨ ∃ j < t, w.2 j % m = i := by
  induction t with
  | zero => simp [insertAll,scan]
  | succ t ih =>
    change store (insertAll m w g t) _ true _ = true ↔ _
    by_cases h : w.2 t % m = i
    · rw [h,store_same]
      exact iff_of_true rfl (.inr ⟨t,Nat.lt_succ_self _,h⟩)
    rw [store_other _ _ (Ne.symm h),ih]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨j,u,p⟩
      exact ⟨j,Nat.lt_succ_of_lt u,p⟩
    rintro ⟨j,u,p⟩
    exact ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ u) (fun e => h (e ▸ p)),p⟩

def add (m : ℕ) (w : Ids) (g : Mem Bool) := insertAll m w g w.1

theorem bucket (v : Correct z) (h : k < z.plan.1)
    (a : pt z.plan k ≤ o) (b : o < pt z.plan (k+1)) :
    add z.span (z.bags o) g i = true ↔ g i = true ∨ i < z.span ∧ z.atCell k i = o := by
  rw [add,inserted,← key_sound v h a b]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,u,p⟩
    obtain ⟨m,d⟩ := (preimages_spec z.key z.total o).valid j u
    exact ⟨_,m,of_decide_eq_true d,p⟩
  rintro ⟨j,m,d,e⟩
  obtain ⟨r,t,s⟩ := (preimages_spec z.key z.total o).all j m (decide_eq_true d)
  exact ⟨r,t,by rw [Sheet.bags,s,e]⟩

/-! Reuse the prior mask within a run, begin with an empty mask at its head and apply only this slot's positive events. -/
abbrev Bags := (ℕ × Mem Ids) × Mem Bool
def contents (z : Sheet) : Bags := ((z.span,z.bags),z.marks)
def row (e : Bags) (o : ℕ) (U : Grid Bool) :=
  add e.1.1 (e.1.2 o) (if o = 0 ∨ e.2 (o-1) then (fun _ => false) else U (o-1))
def accumulate (e : Bags) :=
  scan (fun _ _ => false : Grid Bool) fun o z => store z o (row e o z)
def masks (z : Sheet) := accumulate (contents z) z.count

theorem first_mark (v : Correct z) (h : k < z.plan.1) :
    pt z.plan k = 0 ∨ z.marks (pt z.plan k-1) = true := by
  cases k with
  | zero => exact .inl v.blocks.zero
  | succ k => exact .inr (Pack.tips_hit (Nat.lt_of_succ_lt h))

theorem next_mark (v : Correct z) (h : k < z.plan.1)
    (a : pt z.plan k ≤ o) (b : o+1 < pt z.plan (k+1)) :
    ¬ (o+1=0 ∨ z.marks (o+1-1) = true) := by
  rintro (u|u)
  · omega
  obtain ⟨j,q,f⟩ := (Pack.pinSet_spec ..).mp u
  change j < z.plan.1 at q
  simp only [Pack.tips,tab_in _ _ q,Nat.add_sub_cancel] at f
  have y := v.blocks.next q
  have c : j = k := same_block v.blocks q h ((v.blocks.lower q).trans_eq f)
    (by omega) a (Nat.lt_of_succ_lt b)
  subst j
  omega

theorem preserved (e : Bags) (a : o < k) :
    accumulate e k o = row e o (accumulate e o) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change store (accumulate e k) k _ o = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with y|rfl
    · rw [store_other _ _ y.ne,ih y]
    rw [store_same];rfl

theorem rebuild (v : Correct z) (h : k < z.plan.1)
    (a : pt z.plan k ≤ o) (b : o < pt z.plan (k+1)) :
    row (contents z) o (accumulate (contents z) o) = z.mask k o := by
  induction o,a using Nat.le_induction with
  | base =>
    funext i
    rw [row,ite_eq_left (show pt z.plan k = 0 ∨ (contents z).2 (pt z.plan k-1) = true from first_mark v h)]
    change add z.span (z.bags (pt z.plan k)) (fun _ => false) i = _
    apply Bool.eq_iff_iff.mpr
    rw [bucket v h le_rfl b,Sheet.mask,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    simp only [Bool.false_eq_true,false_or]
    exact and_congr_right (fun e => ⟨le_of_eq,fun y => le_antisymm y (v.enter _ h _ e).1⟩)
  | succ o a ih =>
    funext i
    have e := next_mark v h a b
    rw [row,ite_eq_right (show ¬ (o+1=0 ∨ (contents z).2 (o+1-1) = true) from e),Nat.add_sub_cancel]
    rw [preserved _ (Nat.lt_succ_self _),ih (Nat.lt_of_succ_lt b)]
    apply Bool.eq_iff_iff.mpr
    rw [show (contents z).1.1 = z.span from rfl,show (contents z).1.2 = z.bags from rfl,bucket v h (Nat.le_succ_of_le a) b]
    simp only [Sheet.mask,Bool.and_eq_true,decide_eq_true_eq]
    omega

theorem Correct.masks_eq (v : Correct z) (h : k < z.plan.1)
    (a : pt z.plan k ≤ o) (b : o < pt z.plan (k+1)) :
    masks z o = z.mask k o :=
  (preserved _ (b.trans_le (v.blocks.upper h))).trans (rebuild v h a b)

/-! The sum of the lengths of all buckets touched is bounded by the number of coordinate-interval pairs. -/
def charge (z : Sheet) : ℝ := (z.count:ℝ)+z.total+z.plan.1+1
theorem charge_pos (z : Sheet) : 1 ≤ charge z :=
  le_add_of_nonneg_left (by positivity)

theorem contents_paid (a : ι → Sheet) :
    Paid F a (fun i => contents (a i)) (fun i => charge (a i)) := by
  let c := Fixed.var (F:=F) (X:=Sheet)
  let r := Fixed.var (F:=F) (X:=Sheet × ℕ)
  let n := r.fst.fst.snd
  let k := r.snd.quot n
  let o := (r.fst.snd.snd.get k).get (r.snd.rem n)
  let j := Fixed.by_test (o.lt (r.fst.snd.fst.snd.get (k.inc (.num 1))).snd)
    o r.fst.fst.fst
  have h : Budget (fun i => charge (a i)) := fun i => charge_pos _
  have b (i) : ((a i).total:ℝ) ≤ charge (a i) := by
    unfold charge
    linarith [Nat.cast_nonneg (α:=ℝ) (a i).count,Nat.cast_nonneg (α:=ℝ) (a i).plan.1]
  have q (i) : ((a i).plan.1:ℝ) ≤ charge (a i) := by
    unfold charge
    linarith [Nat.cast_nonneg (α:=ℝ) (a i).count,Nat.cast_nonneg (α:=ℝ) (a i).total]
  have u := (c.snd.fst.fst.times c.fst.snd).preimages j a h b
  have w := (Paid.input (F:=F) (a:=a)).snd.fst.seq (Pack.paid_tips _ h q) |>.seq (Pack.paid_pinSet _ h q)
  exact (Paid.input.fst.snd.pair u).pair w

abbrev Step := ((ℕ × Bags) × ℕ) × Grid Bool
def effort (e : Bags) (j : ℕ) : ℝ := ((e.1.2 j).1:ℝ)+1
theorem row_paid (a : ι → Step) :
    Paid F a (fun i => row (a i).1.1.2 (a i).1.2 (a i).2)
      (fun i => effort (a i).1.1.2 (a i).1.2) := by
  let p := Fixed.var (F:=F) (X:=Step)
  let w := p.fst.fst.snd
  let i := p.fst.snd
  let b := i.dec (.num 1)
  let g := ((i.eq (.num 0)).either (w.snd.get b)).branch
    (Fixed.bit false).empty (p.snd.get b)
  let r := Fixed.var (F:=F) (X:=(Step × ℕ) × Mem Bool)
  let j := (r.fst.fst.seq (w.fst.snd.get i)).snd.get r.fst.snd
  have h : Budget (fun i => effort (a i).1.1.2 (a i).1.2) := fun _ => by simp [effort]
  have s := (w.fst.snd.get i).fst.payScan g
    (r.snd.put (j.rem (r.fst.fst.seq w.fst.fst)) (.bit true)) a h
    (fun _ => le_add_of_nonneg_right zero_le_one)
  apply s.congr
  intro i
  simp only [row,add,insertAll,Bool.or_eq_true,decide_eq_true_eq]

theorem total (z : Sheet) : ∑ o ∈ range z.count, effort (contents z) o ≤ charge z := by
  have p : (∑ o ∈ range z.count, ((z.bags o).1:ℝ)) ≤ (z.total:ℝ) := by
    exact_mod_cast total_keys z.key z.total z.count
  simp only [effort,contents,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,charge]
  linarith [Nat.cast_nonneg (α:=ℝ) z.plan.1]

/-! Amortized construction of the entire persistent mask sequence. -/
theorem paid_masks (a : ι → Sheet) :
    Paid F a (fun i => masks (a i)) (fun i => charge (a i)) := by
  let t := fun i => (a i).count
  let s := fun i => accumulate (contents (a i))
  let b := fun i => ((a i).count,contents (a i))
  let u := fun i => effort (contents (a i))
  have h : Budget (fun i => charge (a i)) := fun _ => charge_pos _
  have e (i j) (_ : j < t i) : 1 ≤ u i j := by simp [u,effort]
  have f := Paid.input (F:=F) (a:=a) (T:=fun i => charge (a i))
  refine (f.fst.fst.pair (contents_paid a)).seq
    (Paid.amortized (n:=t) (s:=s) (a:=b) h e 1 (fun i => ?_) Paid.input.fst
      ((Fixed.bit false).empty.empty.paid b h) ?_)
  · rw [Nat.cast_one,one_mul]
    exact total (a i)
  let X := fun j : NR53.Tick t => ((b j.1,j.2.val),s j.1 j.2.val)
  let z := Fixed.var (F:=F) (X:=Step × Mem Bool)
  exact (Paid.input.pair (row_paid X)).thenFixed
    (z.fst.snd.put z.fst.fst.snd z.snd) (fun j => e _ _ j.2.isLt)

/-! Read a single bit through the mixed-address directory. Binary search locates the first occurrence in its interval. -/
section

abbrev Raw := (Agenda.Layout × ℕ) × (Pack.Strip × Pack.Strip) × Mem ℕ
namespace Raw
variable (a : Raw)
abbrev route := a.1.1
abbrev count := a.route.total
abbrev span := a.1.2
abbrev upper := a.2.1.1
abbrev lower := a.2.1.2
abbrev old := a.2.2
def plan := Agenda.combined a.route a.upper a.lower
def bit (o i : ℕ) :=
  if a.route.high o then a.upper.mask (a.route.origin o) i
  else a.lower.mask (a.route.lowIndex o) (a.old i)
def present (d : Table) (k i o : ℕ) :=
  if decide (o < pt d k) then false else
  if decide (o < pt d (k+1)) then a.bit o i else true
def first (d : Table) (k i : ℕ) := Bisect.boundary (a.present d k i) a.count
def row (d : Table) (k : ℕ) := tab 0 a.span (a.first d k)
def grid (d : Table) := tab (fun _ => 0) d.1 (a.row d)

theorem grid_read (b : k < d.1) (e : i < a.span) :
    a.grid d k i = a.first d k i := by
  rw [grid,tab_in _ _ b,row,tab_in _ _ e]

end Raw
variable {a₀ : Raw}

structure Sorted (a₀ : Raw) (d : Table) : Prop where
  blocks : Blocks a₀.count (fun _ => 0) d
  grow : ∀ k < d.1, ∀ o p, pt d k ≤ o → o ≤ p → p ≤ tip d k →
    ∀ i < a₀.span, a₀.bit o i = true → a₀.bit p i = true

theorem Sorted.gate (g : Sorted a₀ d)
    (b : k < d.1) (e : i < a₀.span) :
    pt d k ≤ a₀.grid d k i ∧ a₀.grid d k i ≤ pt d (k+1) ∧
    ∀ o, pt d k ≤ o → o < pt d (k+1) →
      (a₀.bit o i = true ↔ a₀.grid d k i ≤ o) := by
  have u : pt d (k+1) ≤ a₀.count := g.blocks.upper b
  have s := g.blocks.step _ b
  have t := Bisect.spec (show a₀.present d k i a₀.count = true by
    simp [Raw.present,show ¬a₀.count < pt d k by omega,show ¬a₀.count < pt d (k+1) by omega])
  rw [Raw.grid_read _ b e]
  let q := a₀.first d k i
  have z : a₀.present d k i q = true := t.2.1
  have y : 0 < q → a₀.present d k i (q-1) = false := t.2.2
  simp only [Raw.present,decide_eq_true_eq] at z y
  have low : pt d k ≤ q := by split at z <;> first | contradiction | omega
  have high : q ≤ pt d (k+1) := by
    by_contra! l
    specialize y (by omega)
    split_ifs at y <;> first | contradiction | omega
  refine ⟨low,high,?_⟩
  intro o a h
  change _ ↔ q ≤ o
  constructor
  · intro p
    by_contra! c
    specialize y (by omega)
    rw [ite_eq_right (by omega),ite_eq_left (by omega)] at y
    exact Bool.false_ne_true (y.symm.trans (g.grow _ b _ (q-1) a
      (by omega) (by rw [tip];omega) i e p))
  intro c
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at z
  exact g.grow _ b _ o low c (Nat.le_sub_one_of_lt h) i e z

def sheet (a₀ : Raw) (d : Table) : Sheet := ((a₀.count,a₀.span),d,a₀.grid d)

theorem Sorted.checked (g : Sorted a₀ d) : Correct (sheet a₀ d) := by
  refine ⟨g.blocks,fun k h i e => ?_⟩
  exact ⟨(g.gate h e).1,(g.gate h e).2.1⟩

theorem Sorted.bit (g : Sorted a₀ d) (h : k < d.1)
    (a : pt d k ≤ o) (b : o < pt d (k+1)) :
    masks (sheet a₀ d) o = tab false a₀.span (a₀.bit o) := by
  rw [g.checked.masks_eq h a b]
  funext i
  apply Bool.eq_iff_iff.mpr
  by_cases y : i < a₀.span
  · simp only [Sheet.mask,sheet,Sheet.span,Sheet.atCell,y,decide_true,Bool.true_and,
      tab_in _ _ y]
    have t := (g.gate h y).2.2 _ a b
    exact ⟨fun u => t.mpr (of_decide_eq_true u),fun u => decide_eq_true (t.mp u)⟩
  simp [Sheet.mask,sheet,Sheet.span,tab,y]

end

/-! The transported masks are coordinatewise monotone in the mixed intervals. -/
section
variable {a₀ : Raw}

section
open Agenda Pack

structure Within (a₀ : Raw) (n r p : ℕ) : Prop where
  route : Routing a₀.route a₀.upper a₀.lower
  high : Strata a₀.upper a₀.span r
  low : Strata a₀.lower n p
  old : ∀ i < a₀.span, a₀.old i < n

theorem read_high (r : Routing a₀.route a₀.upper a₀.lower)
    (g : a₀.route.origin o = t) (b : t < a₀.upper.count) :
    a₀.bit o i = a₀.upper.mask t i := by
  simp only [Raw.bit,Layout.high,r.count,g,b,decide_true,ite_true]

theorem read_low (r : Routing a₀.route a₀.upper a₀.lower)
    (g : a₀.route.origin o = a₀.upper.count+t) :
    a₀.bit o i = a₀.lower.mask t (a₀.old i) := by
  simp only [Raw.bit,Layout.high,Layout.lowIndex,r.count,g,decide_eq_true_eq,
    ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

theorem Within.sorted (w : Within a₀ n r p) : Sorted a₀ a₀.plan := by
  have y := emptyKey w.route.stops
  refine ⟨y,?_⟩
  intro q h o j c b f i e g
  have z : pt a₀.plan q + len a₀.plan q = tip a₀.plan q := Agenda.position y h
  let l := o - pt a₀.plan q
  let u := j - pt a₀.plan q
  have a : l ≤ u := Nat.sub_le_sub_right b _
  have m : u ≤ len a₀.plan q := by unfold u;omega
  obtain ⟨μ,d,k,v⟩ := w.route.mapped (boundary_last w.high) (boundary_last w.low) h
  have t : u ≤ len μ.table k := m.trans_eq v.size
  have v₀ := v.inverse l (a.trans t)
  have v₁ := v.inverse u t
  rw [show pt (combined a₀.route a₀.upper a₀.lower) q + l = o from Nat.add_sub_of_le c] at v₀
  rw [show pt (combined a₀.route a₀.upper a₀.lower) q + u = j from Nat.add_sub_of_le (c.trans b)] at v₁

  rcases v.original with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Nat.zero_add] at v₀ v₁
    have f := w.high.ranges
    have s := (Nat.add_le_add_left t _).trans_eq (Agenda.position (emptyKey (boundary_last w.high)) v.valid)
    have z := s.trans_lt (f.blocks.room v.valid)
    rw [read_high w.route v₀ ((Nat.add_le_add_left a _).trans_lt z)] at g
    rw [read_high w.route v₁ z]
    exact f.grow _ v.valid _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left a _) s i e g
  rw [read_low w.route v₀] at g
  rw [read_low w.route v₁]
  have f := w.low.ranges
  have s := (Nat.add_le_add_left t _).trans_eq (Agenda.position (emptyKey (boundary_last w.low)) v.valid)
  exact f.grow _ v.valid _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left a _) s _ (w.old i e) g

end

/-! Bound the cost of each binary search through actual file and range handles. -/
namespace Raw

theorem fixed_bit {f : X → Raw} {o i : X → ℕ} (y : Fixed F f)
    (p : Fixed F o) (w : Fixed F i) : Fixed F (fun x => (f x).bit (o x) (i x)) := by
  let l := y.fst.fst
  let k := l.snd.snd.get p
  let m := l.fst.fst
  let a := (y.snd.fst.fst.fst.snd.get k).snd.snd.snd.snd
  let b := (y.snd.fst.snd.fst.snd.get (k.dec m)).snd.snd.snd.snd
  exact (k.lt m).branch (a.get w) (b.get (y.snd.snd.get w))
abbrev Look := ((Raw × Table) × ℕ) × ℕ
def seek (x : Raw) : ℝ := logFactor x.count
def rowTime (x : Raw) := ((x.span:ℝ)+1)*seek x
def gridTime (x : Raw) (d : Table) := ((d.1:ℝ)+1)*rowTime x

theorem seek_pos (x : Raw) : 1 ≤ seek x := by
  unfold seek;exact_mod_cast logFactor_pos _

theorem row_pos (x : Raw) : 1 ≤ rowTime x :=
  one_le_mul_of_one_le_of_one_le (by simp) (seek_pos _)

theorem grid_pos (x : Raw) (d : Table) : 1 ≤ gridTime x d :=
  one_le_mul_of_one_le_of_one_le (by simp) (row_pos _)

theorem paid_first (a : ι → Look) :
    Paid F a (fun j => first (a j).1.1.1 (a j).1.1.2 (a j).1.2 (a j).2)
      (fun j => seek (a j).1.1.1) := by
  have y := Fixed.var (F:=F) (X:=Look × ℕ)
  have f := y.fst.fst.fst.fst
  have d := y.fst.fst.fst.snd.snd
  have k := y.fst.fst.snd
  have g := fixed_bit f y.snd y.fst.snd
  have r := (y.snd.lt (d.get k).snd).branch (.bit false)
    ((y.snd.lt (d.get (k.inc (.num 1))).snd).branch g (.bit true))
  have u := Fixed.var (F:=F) (X:=Look)
  have t := Bisect.paid (a:=a) (f:=fun j => present (a j).1.1.1 (a j).1.1.2 (a j).1.2 (a j).2)
    (T:=fun _ => 1) (fun _ => le_rfl) (u.fst.fst.fst.fst.fst.fst.fst.inc u.fst.fst.fst.fst.fst.fst.snd)
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at t
  exact t

theorem paid_row (a : ι → (Raw × Table) × ℕ) :
    Paid F a (fun j => row (a j).1.1 (a j).1.2 (a j).2) (fun j => rowTime (a j).1.1) := by
  have g : Budget (fun j => rowTime (a j).1.1) := fun _ => row_pos _
  have u := Fixed.var (F:=F) (X:=(Raw × Table) × ℕ)
  exact Paid.tabulate (n:=fun j => (a j).1.1.span) (base:=fun _ => 0)
    (f:=fun j => first (a j).1.1 (a j).1.2 (a j).2) (U:=fun j => seek (a j).1.1) g
    (fun _ => seek_pos _) 1 (fun j => by
      rw [Nat.cast_one,one_mul,rowTime]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (seek_pos _)))
    (u.fst.fst.fst.snd.paid a g) ((Fixed.num 0).paid a g) (paid_first _)

theorem paid_grid (a : ι → Raw × Table) :
    Paid F a (fun j => grid (a j).1 (a j).2) (fun j => gridTime (a j).1 (a j).2) := by
  have g : Budget (fun j => gridTime (a j).1 (a j).2) := fun _ => grid_pos _ _
  have u := Fixed.var (F:=F) (X:=Raw × Table)
  exact Paid.tabulate (n:=fun j => (a j).2.1) (base:=fun _ _ => 0)
    (f:=fun j => row (a j).1 (a j).2) (U:=fun j => rowTime (a j).1) g
    (fun _ => row_pos _) 1 (fun j => by
      rw [Nat.cast_one,one_mul,gridTime]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (row_pos _)))
    (u.snd.fst.paid a g) ((Fixed.num 0).empty.paid a g) (paid_row _)

theorem paid_sheet (a : ι → Raw × Table) :
    Paid F a (fun j => sheet (a j).1 (a j).2) (fun j => gridTime (a j).1 (a j).2) := by
  let x := Fixed.var (F:=F) (X:=Raw × Table)
  let y := x.fst.fst.fst.fst
  exact (((y.fst.inc y.snd).pair x.fst.fst.snd).paid a (fun _ => grid_pos ..)).pair
    (Paid.input.snd.pair (paid_grid a))

end Raw

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
