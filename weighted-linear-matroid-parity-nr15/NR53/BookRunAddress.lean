import NR53.BookRunSurvey
import NR53.BookRunMax

/-! Recover all last witnesses by probing only the old pivots of rows. A successful comparison implies a nonempty old row bucket. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

section

def witnesses (z : Library F) (o : ℕ) :=
  via (center z.1.file o) (testAt z o) (parent z o) z.1.file.rows
def directory (z : Library F) := tab (fun _ => 0) z.1.file.count (witnesses z)
def key (z : Library F) (d : Grid ℕ) (o j : ℕ) :=
  if d o j = 0 then z.1.file.width else d o j-1

theorem via_agree {f g u r : Mem ℕ} {s t₀ : Mem Bool} (a : ∀ i < m, u i = r i)
    (b : ∀ i < m, f (r i) = g (r i)) (c : ∀ i < m, s (r i) = t₀ (r i)) :
    via f s u m = via g t₀ r m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := Nat.lt_succ_self m
    change collectOne (f (u m)) (u m) (s (u m)) (via f s u m) =
      collectOne (g (r m)) (r m) (t₀ (r m)) (via g t₀ r m)
    rw [a m e,b m e,c m e,ih (fun i v => a i (Nat.lt_succ_of_lt v))
      (fun i v => b i (Nat.lt_succ_of_lt v)) (fun i v => c i (Nat.lt_succ_of_lt v))]

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem in_bounds (h : o < z.1.file.count) (e : i < z.1.file.width) :
    parent z o i < z.1.file.width := by
  rw [g.old h e,old_eq _ _ _ e,point]
  split
  · rcases (Fast.depth z.1.file i o).eq_zero_or_pos with d|d
    · rw [head_start d];exact g.root.bound _ e
    obtain ⟨a,_,_,w⟩ := g.good.most_recent e h.le d
    rw [w];exact (g.nested.has _ (a.trans h)).1
  exact g.root.bound _ e

theorem witnesses_eq (h : o < z.1.file.count) :
    witnesses z o = (event z.1.file p tip o).bind.1.hits := by
  let y := (event z.1.file p tip o).bind.1
  have a (i) (e : i < z.1.file.rows) : parent z o i = y.old i := g.old h (e.trans_le g.row)
  have l (i) (e : i < z.1.file.rows) : y.old i < z.1.file.width := by
    rw [← a i e]
    exact g.in_bounds h (e.trans_le g.row)
  refine (via_agree (m:=z.1.file.rows) (g:=y.now) (t₀:=y.test) a
    (fun i e => (now_eq p tip o (l i e)).symm) (fun i e => g.test h (l i e))).trans ?_
  refine via_eq (n:=z.1.file.width) l ?_
  intro j _ t
  have b : y.after (y.now j) < y.before j*2 :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp t).2
  have r : 0 < (preimages y.old z.1.file.rows j).1 :=
    show 0 < y.before j by omega
  obtain ⟨k,e⟩ := (preimages_spec y.old z.1.file.rows j).valid 0 r
  exact ⟨_,k,of_decide_eq_true e⟩

theorem key_eq (h : o < z.1.file.count) (j : ℕ) :
    key z (directory z) o j =
      (event z.1.file p tip o).bind.1.keyAt (event z.1.file p tip o).bind.1.hits j := by
  rw [key,directory,tab_in _ _ h,g.witnesses_eq h];rfl

end Accurate

end

/-! Compute one normalized entry of the extra row from the queried prefix prices. -/
section

def weightAt (z : Library F) (o i : ℕ) : F :=
  if valueAt z o (peak z.1.file o) = valueAt z o i then z.1.file.vectors o i else 0
def coeffAt (z : Library F) (o i : ℕ) : F :=
  if i < z.1.file.width then
    if i = peak z.1.file o then 1 else weightAt z o i / weightAt z o (peak z.1.file o)
  else 0

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem charge_at (h : o < z.1.file.count) (e : i < z.1.file.width) :
    valueAt z o i = (event z.1.file p tip o).value i := by
  rw [valueAt,g.earlier h.le e]
  exact (Restitch.value (x:=z.1.file) rfl p tip o ⟨i,e⟩).symm

theorem weighted (h : o < z.1.file.count) (e : i < z.1.file.width) :
    weightAt z o i = (event z.1.file p tip o).row i := by
  have y : i < (event z.1.file p tip o).len := e
  rw [Step.row,tab_in _ _ y,weightAt,g.charge_at h e,g.charge_at h (g.nested.has _ h).1];rfl

theorem row_eq (h : o < z.1.file.count) : coeffAt z o = (event z.1.file p tip o).bind.coeff := by
  funext i
  rw [Bind.coeff,extent_eq,coeffAt]
  by_cases e : i < z.1.file.width
  · rw [tab_in _ _ e,ite_eq_left e,g.weighted h e,g.weighted h (g.nested.has _ h).1]
    let y := event z.1.file p tip o
    change (if i = y.pin then 1 else y.row i / y.row y.pin) =
      if i = y.pin then 1 else if true = true then
        if i = y.pin then 0 else y.row i / y.row y.pin else 0
    by_cases w : i = y.pin <;> simp [w]
  rw [ite_eq_right e,tab_out _ _ (le_of_not_gt e)]

end Accurate

end

/-! Scalar card, pointer and selector queries reproduce all entries of the published pair of pages. -/
section

def cardAt (z : Library F) (o j i : ℕ) : Recovery.Card :=
  if i < z.1.file.width then
    ((decide (center z.1.file o i = j),decide (i < z.1.file.rows),false),
      parent z o i,valueAt z o i,false,0)
  else zeroCard

def linkAt (z : Library F) (o j i : ℕ) : Pointer :=
  if i < z.1.file.width then
    if staysAt z o j && decide (i = j) then (recordAt (z,o,j)).root
    else (recordAt (z,o,i)).head
  else vacantPointer

def selectAt (z : Library F) (o j i : ℕ) : Selector :=
  let y := slotAt (z,o,j)
  if decide (i < z.1.file.width) && decide (center z.1.file o i = j) then
    linkValue j (parent z o i) (loc z.1.file o j) y.depth (y.table i)
  else zeroSel

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem cards (h : o < z.1.file.count) (j : ℕ) :
    cardAt z o j = (event z.1.file p tip o).bind.cards j := by
  funext i
  let y := (event z.1.file p tip o).bind
  change cardAt z o j i = y.cards j i
  rw [Bind.cards,stripe_at,Bind.base,cardAt]
  have v : y.1.extent = z.1.file.width := rfl
  rw [v]
  by_cases e : i < z.1.file.width
  · have d : center z.1.file o i = y.1.now i := (now_eq p tip _ e).symm
    have b : parent z o i = y.1.old i := g.old h e
    have u : valueAt z o i = y.2.2.2.1 i :=
      (g.charge_at h e).trans (tab_in (0:ℤ) (event z.1.file p tip o).value e).symm
    rw [tab_in _ _ e,ite_eq_left e,d,b,u]
    by_cases r : y.1.now i = j
    · rw [ite_eq_left ⟨e,r⟩,decide_eq_true r];rfl
    rw [ite_eq_right (fun a => r a.2),decide_eq_false r];rfl
  rw [ite_eq_right e,ite_eq_right (fun a => e a.1),tab_out _ _ (le_of_not_gt e)]

theorem selects (h : o < z.1.file.count) (b : j < z.1.file.width) :
    selectAt z o j = (event z.1.file p tip o).bind.tables j := by
  funext i
  rw [read_table]
  simp only [selectAt,Bool.and_eq_true,decide_eq_true_iff]
  by_cases e : i < z.1.file.width
  · rw [g.slots _ h.le _ b,g.old h e,old_eq _ _ _ e]
  simp [e]

end Accurate

end

/-! A pivot page and its junction page are recovered exactly, including all array tails. -/
section

def publish (z : Library F) (d : Grid ℕ) (o j : ℕ) : Recovery.Page F :=
  storeSeed (Packing.seed z.1.file.width (key z d o j) j (cardAt z o j) (z.1.file.blocks o)
    (coeffAt z o) (linkAt z o j))

def node (z : Library F) (o j : ℕ) : Recovery.Page F :=
  junction F z.1.file.width (selectAt z o j)

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem heads (h : o < z.1.file.count) (e : i < z.1.file.width) :
    (event z.1.file p tip o).bind.heads i = (recordAt (z,o,i)).head := by
  rw [Bind.heads,extent_eq,tab_in _ _ e]
  exact congrArg Slot.head (g.slots o h.le i e).symm

theorem links (h : o < z.1.file.count) (e : j < z.1.file.width) :
    linkAt z o j = (event z.1.file p tip o).bind.links (event z.1.file p tip o).bind.heads j := by
  funext i
  rw [linkAt,Bind.links,← g.stays h e]
  by_cases u : i < z.1.file.width
  · rw [ite_eq_left u]
    by_cases v : staysAt z o j = true
    · rw [ite_eq_left v,v,Bool.true_and]
      by_cases w : i = j
      · subst i
        rw [ite_eq_left (decide_eq_true rfl),store_same]
        exact congrArg Slot.root (g.slots o h.le j e)
      rw [ite_eq_right (mt of_decide_eq_true w),store_other _ _ w,g.heads h u]
    rw [ite_eq_right v,ite_eq_right (by simp [v]),g.heads h u]
  have t : (event z.1.file p tip o).bind.heads i = vacantPointer := by
    rw [Bind.heads,extent_eq,tab_out _ _ (le_of_not_gt u)]
  rw [ite_eq_right u]
  split
  · rw [store_other _ _ (by omega : i ≠ j),t]
  exact t.symm

theorem published (h : o < z.1.file.count) (e : j < z.1.file.width) :
    let b := (event z.1.file p tip o).bind
    publish z (directory z) o j = b.publish b.1.hits b.cards b.coeff b.heads j := by
  dsimp only
  rw [publish,g.key_eq h,g.cards h,g.row_eq h,g.links h e];rfl

theorem junction_eq (h : o < z.1.file.count) (e : j < z.1.file.width) :
    node z o j = junction F z.1.file.width ((event z.1.file p tip o).bind.tables j) := by
  rw [node,g.selects h e]

end Accurate

end

/-! The two pages written at any time remain unchanged up to the end. Positions outside the written region stay blank. -/
section

def limit (x : Refill.File F) (o : ℕ) := 1+o*(2*x.width)
def pages (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) := (run x p tip o).2.2.2

theorem untouched_high {Y : Type} (u : Mem Y) (f g : ℕ → Y) (h : b+2*n ≤ i) :
    writePairs u b f g n i = u i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (store (writePairs u b f g n) (b+2*n) (f n)) (b+2*n+1) (g n) i = _
    rw [store_other _ _ (by omega : i ≠ b+2*n+1),store_other _ _ (by omega : i ≠ b+2*n)]
    exact ih (by omega)

theorem next_limit (x : Refill.File F) (o : ℕ) :
    limit x (o+1) = limit x o + 2*x.width := by
  rw [limit,limit,Nat.succ_mul o,Nat.add_assoc]

theorem step_pages (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) :
    let b := (event x p tip o).bind
    pages x p tip (o+1) = writePairs (pages x p tip o) (limit x o)
      (b.publish b.1.hits b.cards b.coeff b.heads) (fun j => junction F x.width (b.tables j)) x.width := by
  dsimp only
  rw [limit,← addr_eq x p tip o];rfl

theorem secure (p : ℕ) (tip : Mem ℕ) (h : a ≤ o) (b : i < limit x a) :
    pages x p tip o i = pages x p tip a i := by
  induction o,h using Nat.le_induction with
  | base => rfl
  | succ o h ih =>
    have y : limit x a ≤ limit x o := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    rw [step_pages,write_keep _ _ _ _ _ (b.trans_le y),ih]

theorem blank (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) (h : limit x o ≤ i) :
    pages x p tip o i = zeroBook F i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [next_limit] at h
    rw [step_pages,untouched_high _ _ _ h,ih ((Nat.le_add_right _ _).trans h)]

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem archived (h : o < z.1.file.count) (e : j < z.1.file.width) :
    let a := loc z.1.file o j
    let b := pages z.1.file p tip z.1.file.count
    b a = publish z (directory z) o j ∧ b (a+1) = node z o j := by
  let x := z.1.file
  let u := (event x p tip o).bind
  have l : loc x o j+1 < limit x (o+1) := by
    rw [next_limit]
    change limit x o+2*j+1 < limit x o + 2*z.1.file.width
    omega
  dsimp only
  rw [secure p tip h (Nat.lt_of_succ_lt l),secure p tip h l,step_pages,
    g.published h e,g.junction_eq h e]
  exact write_both _ (limit x o) (u.publish u.1.hits u.cards u.coeff u.heads)
    (fun i => junction F x.width (u.tables i)) e

end Accurate

end

/-! Each price, old pivot, indicator and row majority test uses only constantly many charged prefix reads. -/
theorem pay_view (a : ι → Inspect F) :
    Paid F a (fun i => prefixAt (a i).1.1.fast (a i).2.2 (a i).2.1)
      (fun i => Fast.price (a i).1.1.fast) := (pay_echo a).fst

theorem pay_parent (a : ι → Inspect F) :
    Paid F a (fun i => parent (a i).1 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have v := Fixed.var (F:=F) (X:=Inspect F × Info F)
  have q := v.fst.fst.fst.fst.fst.fst.fst.fst
  have i := v.fst.snd.snd
  exact (Paid.input.pair (pay_view a)).thenFixed
    ((fix_touches q v.fst.snd.fst i).branch v.snd.fst.fst (q.snd.get i)) (fun _ => price_pos _)

theorem pay_strong (a : ι → Inspect F) :
    Paid F a (fun i => strong (a i).1 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have y := (pay_latest a).fst.snd.fst
  have v := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Bool)
  exact (((pay_parent a).pair Paid.input.snd.snd).pair y).thenFixed
    ((v.fst.fst.eq v.fst.snd).both v.snd) (fun _ => price_pos _)

theorem pay_stay (a : ι → Inspect F) :
    Paid F a (fun i => staysAt (a i).1 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have v := Fixed.var (F:=F) (X:=Inspect F × Bool)
  exact (Paid.input.pair (pay_strong a)).thenFixed
    (v.snd.both (fix_same v.fst.fst.fst v.fst.snd.fst v.fst.snd.snd)) (fun _ => price_pos _)

theorem pay_test (a : ι → Inspect F) :
    Paid F a (fun i => testAt (a i).1 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have v := Fixed.var (F:=F) (X:=Inspect F × Bool)
  have s := v.fst.fst.fst
  have o := v.fst.snd.fst
  have i := v.fst.snd.snd
  have r := s.fst.snd.fst.get o
  have k := fix_center s.fst.fst.fst.fst.fst o i
  exact (Paid.input.pair (pay_strong a)).thenFixed
    (v.snd.both ((r.snd.get k).fst.lt ((r.fst.get i).fst.times (.num 2)))) (fun _ => price_pos _)

/-! Meter the loop over row witnesses, including all prefix and slot probes. -/
abbrev Trace (F : Type) := Library F × ℕ
abbrev Visit (F : Type) := (Trace F × ℕ) × Mem ℕ

def advance (z : Library F) (o i : ℕ) (v : Mem ℕ) :=
  let j := parent z o i
  collectOne (center z.1.file o j) j (testAt z o j) v

theorem fixed_collectOne {X : Type} {k₀ i₀ : X → ℕ} {b₀ : X → Bool} {w : X → Mem ℕ}
    (k : Fixed F k₀) (i : Fixed F i₀) (b : Fixed F b₀) (u : Fixed F w) :
    Fixed F (fun x => collectOne (k₀ x) (i₀ x) (b₀ x) (w x)) := by
  have e := u.get k
  have r := i.inc (.num 1)
  have g : Fixed F (fun x => max (w x (k₀ x)) (i₀ x+1)) := by
    refine ((e.lt r).by_test r e).congr ?_
    intro x
    split
    next h => exact (max_eq_right h.le).symm
    next h => exact (max_eq_left (le_of_not_gt h)).symm
  exact b.branch (u.put k g) u

theorem pay_visit (a : ι → Visit F) :
    Paid F a (fun i => advance (a i).1.1.1 (a i).1.1.2 (a i).1.2 (a i).2)
      (fun i => Fast.price (a i).1.1.1.1.fast) := by
  have b : Budget (fun i => Fast.price (a i).1.1.1.1.fast) := fun _ => price_pos _
  have z := Paid.input (F:=F) (a:=a) (T:=fun i => Fast.price (a i).1.1.1.1.fast)
  have y := z.fst.fst
  have j := (y.fst.pair (y.snd.pair z.fst.snd)).seq (pay_parent _)
  have t := (y.fst.pair (y.snd.pair j)).seq (pay_test _)
  have v := Fixed.var (F:=F) (X:=(Visit F × ℕ) × Bool)
  have l := v.fst.fst.fst.fst
  have f := fix_center l.fst.fst.fst.fst.fst.fst.fst l.snd v.fst.snd
  exact ((z.pair j).pair t).thenFixed (fixed_collectOne f v.fst.snd v.snd v.fst.fst.snd) b

def time (z : Library F) := (z.1.file.rows+1:ℝ)*Fast.price z.1.fast
theorem time_min (z : Library F) : 1 ≤ time z :=
  one_le_mul_of_one_le_of_one_le (by simp) (price_pos _)

theorem pay_witnesses (a : ι → Trace F) :
    Paid F a (fun i => witnesses (a i).1 (a i).2) (fun i => time (a i).1) := by
  have b : Budget (fun i => time (a i).1) := fun _ => time_min _
  have z := Fixed.var (F:=F) (X:=Trace F)
  have n := z.fst.fst.fst.fst.fst.fst.fst.fst.fst.fst
  refine Paid.loop (n:=fun i => (a i).1.1.file.rows)
    (s:=fun i => via (center (a i).1.1.file (a i).2) (testAt (a i).1 (a i).2)
      (parent (a i).1 (a i).2)) (U:=fun i => Fast.price (a i).1.1.fast)
    b (fun _ => price_pos _) 1 ?_ (n.paid a b) ((Fixed.num 0).empty.paid a b) (pay_visit _)
  intro i
  rw [Nat.cast_one,one_mul,time]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (price_pos _))

/-! Build all per-record witness arrays and retain the library for the remaining individual page lookups. -/
def duration (z : Library F) := ((z.1.file.count:ℝ)+1)*time z
def bookCost (q : Cache F) := charge q +
  ((q.1.1.1.count:ℝ)+1)*((q.1.1.1.rows+1:ℝ)*Fast.price q)

theorem duration_pos (z : Library F) : 1 ≤ duration z :=
  one_le_mul_of_one_le_of_one_le (by simp) (time_min _)

theorem pay_directory (a : ι → Library F) :
    Paid F a (fun i => directory (a i)) (fun i => duration (a i)) := by
  let n := fun i => (a i).1.file.count
  have b : Budget (fun i => duration (a i)) := fun _ => duration_pos _
  have y := Fixed.var (F:=F) (X:=Library F)
  refine Paid.tabulate (n:=n) (base:=fun _ _ => 0) (f:=fun i => witnesses (a i))
    (U:=fun i => time (a i)) b (fun _ => time_min _) 1 ?_
    ((fix_records y.fst.fst.fst.fst.fst.fst).paid a b) ((Fixed.num 0).empty.paid a b)
    (pay_witnesses (fun j : Tick n => (a j.1,j.2.val)))
  intro i
  rw [Nat.cast_one,one_mul,duration]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (time_min _))

abbrev Index (F : Type) := Library F × Grid ℕ
def indexed (y : Start F) : Index F := (build y,directory (build y))

theorem book_room (q : Cache F) : charge q ≤ bookCost q :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (zero_le_one.trans (price_pos _))))

theorem pay_indexed (a : ι → Start F) (l : ∀ i, (a i).2.1 ≤ (a i).1.1.1.1.width) :
    Paid F a (fun i => indexed (a i)) (fun i => bookCost (a i).1) := by
  have t := (pay_build a l).mono (U:=fun i => bookCost (a i).1) (fun i => book_room _)
  exact t.pair (t.seq ((pay_directory (fun i => build (a i))).mono
    (fun i => le_add_of_nonneg_left (zero_le_one.trans (space (a i).1).2.2.2))))

/-! Decode a page address by quotient and remainder. Both the zero address and all unused positions are handled explicitly. -/
section

def turn (x : Refill.File F) (i : ℕ) := ((i-1)/2)/x.width
def axisAt (x : Refill.File F) (i : ℕ) := ((i-1)/2)%x.width
def existsAt (x : Refill.File F) (i : ℕ) := decide (0 < i) && decide (i < limit x x.count)
def firstAt (x : Refill.File F) (i : ℕ) := decide (i = loc x (turn x i) (axisAt x i))

def shelve (s : Index F) (i : ℕ) :=
  let x := s.1.1.file
  if existsAt x i then
    if firstAt x i then publish s.1 s.2 (turn x i) (axisAt x i)
    else node s.1 (turn x i) (axisAt x i)
  else zeroBook F i

theorem address (h : existsAt x i = true) :
    turn x i < x.count ∧ axisAt x i < x.width ∧
      (i = loc x (turn x i) (axisAt x i) ∨ i = loc x (turn x i) (axisAt x i)+1) := by
  simp only [existsAt,Bool.and_eq_true,decide_eq_true_iff] at h
  unfold limit at h
  have w : 0 < x.width := by
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,Nat.mul_zero] at h
    omega
  have l : (i-1)/2 < x.count*x.width := by
    rw [show x.count*(2*x.width) = 2*(x.count*x.width) by ring] at h
    omega
  have e := Nat.div_add_mod ((i-1)/2) x.width
  change x.width*turn x i+axisAt x i = _ at e
  have b : turn x i < x.count := (Nat.div_lt_iff_lt_mul w).mpr l
  refine ⟨b,Nat.mod_lt _ w,?_⟩
  have f : loc x (turn x i) (axisAt x i) = 1+2*((i-1)/2) := by
    unfold loc
    calc
      _ = 1 + 2*(x.width * turn x i + axisAt x i) := by ring
      _ = _ := by rw [e]
  omega

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem book : shelve (z,directory z) = (rebuild z.1.file p tip).2.2 := by
  let x := z.1.file
  funext i
  change (if existsAt x i then
        if firstAt x i then publish z (directory z) (turn x i) (axisAt x i)
        else node z (turn x i) (axisAt x i)
      else zeroBook F i) = pages x p tip x.count i
  by_cases h : existsAt x i = true
  · rw [ite_eq_left h]
    obtain ⟨a,b,u⟩ := address h
    obtain ⟨v,w⟩ := g.archived a b
    rw [firstAt]
    rcases u with r|r
    · rw [ite_eq_left (decide_eq_true r)]
      exact v.symm.trans (congrArg (pages x p tip x.count) r.symm)
    rw [ite_eq_right (mt of_decide_eq_true (by omega : i ≠ loc x (turn x i) (axisAt x i)))]
    exact w.symm.trans (congrArg (pages x p tip x.count) r.symm)
  rw [ite_eq_right h]
  simp only [existsAt,Bool.and_eq_true,decide_eq_true_iff] at h
  by_cases u : 0 < i
  · exact (blank x p tip _ (le_of_not_gt (fun r => h ⟨u,r⟩))).symm
  have r : i < limit x 0 := by rw [limit,Nat.zero_mul];omega
  exact (secure p tip (Nat.zero_le x.count) r).symm

end Accurate

end

end NR53.Branched.Restitch.Slim
