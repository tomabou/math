import NR53.WideLabMasksReader
import NR53.HeavyGroupPaid
import NR53.CableSeries

/-! Move the priority counters in batches while saving the exact bid at each interval head. -/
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
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack

section
open Heavy.Group

section

namespace Sheet
variable (z : Sheet)

def sectionAt (k : ℕ) : Heavy.Group.Block :=
  ((z.span,z.count),(pt z.plan k,pt z.plan (k+1)),z.atCell k)

def stepRanks (k : ℕ) (s : Heavy.State) : Heavy.State :=
  let u := (z.sectionAt k).move (values s)
  (u.1,u.2, store s.2.2 (pt z.plan k) (Heavy.bids z.span s))

def ranking := scan (Heavy.initial z.span) z.stepRanks
def compactBids := (z.ranking z.plan.1).2.2
def allBids := (Heavy.prefixAt z.span (masks z) z.count).2.2
end Sheet

namespace Correct
variable (c₀ : Correct z)
include c₀
theorem chain (h : k < z.plan.1) : Chain (z.sectionAt k) (masks z) := by
  refine ⟨(c₀.blocks.step _ h).le,c₀.blocks.upper h,?_⟩
  intro t q f i g
  rw [c₀.masks_eq h q f]
  change (decide (i < z.span) && decide (z.atCell k i ≤ t)) = true ↔ _
  rw [decide_eq_true (show i < z.span from g),Bool.true_and,decide_eq_true_eq]
  all_goals rfl

theorem ahead (a : j < k) (b : k ≤ z.plan.1) :
    pt z.plan j < pt z.plan k := by
  induction k,a using Nat.le_induction with
  | base => exact c₀.blocks.step _ b
  | succ k l ih => exact (ih (by omega)).trans (c₀.blocks.step _ b)

theorem priorities (h : k ≤ z.plan.1) :
    values (z.ranking k) =
      values (Heavy.prefixAt z.span (masks z) (pt z.plan k)) := by
  induction k with
  | zero => rw [c₀.blocks.zero]; rfl
  | succ k ih =>
    have v : k < z.plan.1 := h
    change (z.sectionAt k).move (values (z.ranking k)) = _
    rw [ih (by omega)]
    exact (c₀.chain v).exact (c₀.blocks.step _ v)

theorem later (h : j < k) (g : k ≤ z.plan.1) :
    (z.ranking k).2.2 (pt z.plan j) = Heavy.bids z.span (z.ranking j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change store (z.ranking k).2.2 (pt z.plan k)
      (Heavy.bids z.span (z.ranking k)) (pt z.plan j) = _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|b
    · rw [store_same]
    rw [store_other _ _ (c₀.ahead b (by omega)).ne]
    exact ih b (by omega)

theorem bid (h : k < z.plan.1) :
    z.compactBids (pt z.plan k) = z.allBids (pt z.plan k) := by
  have c : pt z.plan k < z.count := (c₀.blocks.step _ h).trans_le (c₀.blocks.upper h)
  rw [Sheet.compactBids,c₀.later h le_rfl,Sheet.allBids,Heavy.stored c]
  have j := c₀.priorities h.le
  exact congrArg (fun v : Values => Heavy.bids z.span (v.1,v.2,fun _ _ => 0)) j

end Correct

end

/-! Run the priority scan once per compressed interval. -/
namespace Sheet

abbrev Phase := (Sheet × ℕ) × Heavy.State
def rankUnit (z : Sheet) := (z.span:ℝ)+2*z.count+2

theorem unit_width (z : Sheet) : (z.span:ℝ) ≤ rankUnit z := by
  unfold rankUnit; linarith [Nat.cast_nonneg (α:=ℝ) z.count]

theorem unit_budget (z : Sheet) : 1 ≤ rankUnit z := by
  unfold rankUnit; linarith [Nat.cast_nonneg (α:=ℝ) z.count,Nat.cast_nonneg (α:=ℝ) z.span]

def toTask (y : Phase) : Heavy.Group.Task := (sectionAt y.1.1 y.1.2,values y.2)

theorem fixed_task (F : Type) [Field F] [DecidableEq F] : Fixed F toTask := by
  have v := Fixed.var (F:=F) (X:=Phase)
  have z := v.fst.fst
  have k := v.fst.snd
  have d := z.snd.fst.snd
  have l := (d.get k).snd.pair (d.get (k.inc (.num 1))).snd
  exact ((z.fst.snd.pair z.fst.fst).pair (l.pair (z.snd.snd.get k))).pair
    (v.snd.fst.pair v.snd.snd.fst)

theorem paid_rank_step (a : ι → Phase)
    (c : ∀ i, (toTask (a i)).1.hi ≤ (toTask (a i)).1.count) :
    Paid F a (fun i => stepRanks (a i).1.1 (a i).1.2 (a i).2)
      (fun i => rankUnit (a i).1.1) := by
  have b : Budget (fun i => rankUnit (a i).1.1) := fun i => unit_budget _
  have g := ((fixed_task F).paid a b).seq (paid_block _ c)
  have v := Fixed.var (F:=F) (X:=Phase)
  have w := Fixed.var (F:=F) (X:=Phase × ℕ)
  have p := v.fst.fst.fst.snd
  have j := ((Fixed.num 2).times (w.fst.snd.fst.get w.snd)).times w.fst.fst.fst.fst.snd
  have y := p.payTab (.int 0) (Heavy.fixed_cast (j.inc (w.fst.snd.snd.fst.get w.snd))) a b
    (fun _ => unit_width _)
  have t := Fixed.var (F:=F) (X:=Phase × Mem ℤ)
  have d := (t.fst.fst.fst.snd.fst.snd.get t.fst.fst.snd).snd
  have q := (Paid.input.pair y).thenFixed (t.fst.snd.snd.snd.put d t.snd) b
  exact g.fst.pair (g.snd.pair q)

def rankBill (z : Sheet) := ((z.plan.1:ℝ)+1)*rankUnit z

theorem paid_ranks (q : ι → Sheet) (p₀ : ∀ i, Correct (q i)) :
    Paid F q (fun i => compactBids (q i)) (fun i => rankBill (q i)) := by
  let n := fun i => (q i).plan.1
  let h := fun i => rankUnit (q i)
  have v : Budget h := fun _ => unit_budget _
  have r (i) : h i ≤ rankBill (q i) :=
    le_mul_of_one_le_left (v.nonneg _) (le_add_of_nonneg_left (by positivity))
  have b := v.grow r
  have u := Fixed.var (F:=F) (X:=Sheet)
  have d (i) := (unit_width _).trans (r i)
  have l := ((Fixed.num 2).empty.paid q b).pair
    ((u.fst.snd.payTab (.num 0) Fixed.right q b d).pair ((Fixed.int 0).empty.empty.paid q b))
  suffices Paid F q (fun i => ranking (q i) (n i)) (fun i => rankBill (q i)) from this.snd.snd
  refine Paid.loop (s:=fun i => ranking (q i)) (n:=n) b v 1 ?_
    (u.snd.fst.fst.paid q b) l (paid_rank_step _ ?_)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (v.nonneg _)
  intro j
  exact (p₀ j.1).blocks.upper j.2.isLt

end Sheet

end

/-! Logical per-slot semantics and the compressed task. Only the latter is executed by the program. -/
section
open Replace.Adaptive

section

abbrev Script := Sheet × Mem (ℤ × ℤ) × Mem ℤ
namespace Script
variable (s : Script)
abbrev cuts := s.1.plan
abbrev count := s.1.count
abbrev width := s.1.span
abbrev target (o : ℕ) := (s.2.1 o).1
abbrev duration (o : ℕ) := (s.2.1 o).2
abbrev prices := s.2.2
def action (o : ℕ) : Action := (masks s.1 o,s.2.1 o)
def input (n : ℕ) (x : Grid F) : Replace.Adaptive.Input F :=
  ((s.count,n,s.action,s.1.allBids),(s.prices,fun _ => false),x)

def session (n : ℕ) (x : Grid F) : Session F (Fin n) :=
  ⟨s.input n x,Equiv.refl _,solve _,success _⟩

def step := scan (fun _ => (0:ℤ))
  (fun o z => store z (o+1) (z o + s.duration o))

def clock := s.step s.count
def lag (k i : ℕ) := s.clock (s.1.atCell k i) - s.clock (pt s.cuts k)
def item (k : ℕ) : Replace.Delayed.Item :=
  ((masks s.1 (tip s.cuts k),s.target (pt s.cuts k),
    s.clock (pt s.cuts (k+1)) - s.clock (pt s.cuts k)),tab 0 s.width (s.lag k))
def items := tab (((fun _ => false),0,0),fun _ => 0) s.cuts.1 s.item
def ranks := tab (fun _ => 0) s.cuts.1 (fun k => s.1.compactBids (pt s.cuts k))
def task (x : Grid F) : Replace.Delayed.Task F :=
  ((s.cuts.1,s.width,s.items,s.ranks),(s.prices,fun _ => false),x)

theorem read {x : Grid F} (h : o < s.count) (i : Fin n) :
    (s.session n x).input o i = x o i.val := rectangle_in _ h i.isLt

theorem saved (u : i ≤ k) : s.step k i = s.step i i := by
  induction k,u using Nat.le_induction with
  | base => rfl
  | succ k u ih =>
    change store (s.step k) (k+1) _ i = _
    rw [store_other _ _ (by omega),ih]

theorem next (u : i < s.count) :
    s.clock (i+1) = s.clock i + s.duration i := by
  rw [clock,s.saved u,s.saved u.le,step,scan,store_same]

theorem duration_sum (x : Grid F) (n : ℕ) (h : o + k ≤ s.count) :
    (s.session n x).elapsed o k = s.clock (o+k) - s.clock o := by
  induction k with
  | zero => simp [Session.elapsed]
  | succ k ih =>
    rw [Session.elapsed,sum_range_succ]
    change (s.session n x).elapsed o k + s.duration _ = _
    rw [ih (by omega),← Nat.add_assoc,s.next (by omega)]
    omega
end Script
variable {s : Script} {x y : Grid F}

end

/-! The one price shift per block is the actual sum of missing-prefix durations. -/
section
variable {s : Script} {x y : Grid F}
namespace Script

section
variable (v : Correct s.1) (a : s.width = n)

include v a

theorem delay_sum (x : Grid F) (h : k < s.cuts.1) (i : Fin n)
    (l : pt s.cuts k + j ≤ pt s.cuts (k+1)) :
    (s.session n x).delay (pt s.cuts k) j i =
    s.clock (min (s.1.atCell k i.val) (pt s.cuts k+j)) - s.clock (pt s.cuts k) := by
  have w : i.val < s.width := i.isLt.trans_eq a.symm
  induction j with
  | zero =>
    rw [Nat.add_zero,min_eq_right (v.enter _ h _ w).1]
    simp [Session.delay]
  | succ j ih =>
    let o := pt s.cuts k+j
    have t : o < pt s.cuts (k+1) := by unfold o;omega
    rw [Session.delay,sum_range_succ]
    change (s.session n x).delay (pt s.cuts k) j i +
      (if masks s.1 o i.val = true then 0 else s.duration o) =
      s.clock (min _ (pt s.cuts k+(j+1))) - _
    rw [ih (by omega),v.masks_eq h (Nat.le_add_right _ _) t,Sheet.mask,
      decide_eq_true w,Bool.true_and,← Nat.add_assoc]
    simp only [decide_eq_true_eq]
    by_cases y : s.1.atCell k i.val ≤ o
    · rw [ite_eq_left y,min_eq_left y,min_eq_left (y.trans (Nat.le_succ o)),add_zero]
    rw [ite_eq_right y,min_eq_right (Nat.le_of_not_ge y),min_eq_right (Nat.lt_of_not_ge y),
      s.next (t.trans_le (v.blocks.upper h))]
    omega

theorem timetable (x : Grid F) (h : k < s.cuts.1) :
    Timetable (s.session n x) (pt s.cuts k) (len s.cuts k) (s.items k) := by
  have eq : pt s.cuts k + len s.cuts k = tip s.cuts k := Agenda.position v.blocks h
  have tail : pt s.cuts k + (len s.cuts k+1) = pt s.cuts (k+1) := by
    rw [← Nat.add_assoc,eq,v.blocks.next h]
  have bound : pt s.cuts k + (len s.cuts k+1) ≤ s.count := tail.trans_le (v.blocks.upper h)
  rw [items,tab_in _ _ h]
  refine ⟨?_,rfl,?_,?_⟩
  · change masks s.1 (tip s.cuts k) = masks s.1 _
    rw [eq]
  · rw [duration_sum _ _ _ bound,tail]
    rfl
  intro i
  have w : i.val < s.width := i.isLt.trans_eq a.symm
  change tab 0 s.width (s.lag k) i.val = _
  rw [tab_in _ _ w,delay_sum v a _ h _ tail.le,tail,min_eq_left (v.enter _ h _ w).2]
  rfl

end

/-! Batched responses exactly match the per-record session when a pivot stays fixed throughout its interval. -/
def Match (s : Script) (n : ℕ) (x y : Grid F) :=
  ∀ k < s.cuts.1, ∀ i : Fin n, y k i.val = x (tip s.cuts k) i.val

def Chains (s : Script) (n : ℕ) (x : Grid F) :=
  ∀ k < s.cuts.1, ∃ a, Steady (s.session n x) (pt s.cuts k) (len s.cuts k) a

theorem partition (v : Correct s.1) (a : s.width = n)
    (f : s.Match n x y) (w : s.Chains n x) :
    Partitioned (s.session n x) (s.task y) (pt s.cuts) (len s.cuts) := by
  refine ⟨a,rfl,v.blocks.zero,v.blocks.last,?_,?_,w⟩
  · intro k h
    have eq : pt s.cuts k + len s.cuts k = tip s.cuts k := Agenda.position v.blocks h
    rw [← Nat.add_assoc,eq,v.blocks.next h]
  intro k h
  change k < s.cuts.1 at h
  refine ⟨h,timetable v a _ h,?_,1,one_ne_zero,?_⟩
  · change s.ranks k = s.1.allBids _
    rw [ranks,tab_in _ _ h,v.bid h]
  rw [one_smul]
  have eq : pt s.cuts k + len s.cuts k = tip s.cuts k := Agenda.position v.blocks h
  rw [eq]
  change rectangle s.cuts.1 s.width y k = rectangle s.count n x (tip s.cuts k)
  rw [rectangle,rectangle,tab_in _ _ h,tab_in _ _ (v.blocks.room h),a]
  funext j
  by_cases b : j < n
  · rw [tab_in _ _ b,tab_in _ _ b]
    exact f k h ⟨j,b⟩
  simp [tab,b]

/-! Build the prefix-sum clock and each delayed directive at the charged elementary cost. -/
theorem paid_clock (a : ι → Script) (h : Budget T) (q : ∀ i, ((a i).count:ℝ) ≤ T i) :
    Paid F a (fun i => clock (a i)) T := by
  let u := Fixed.var (F:=F) (X:=(Script × ℕ) × Mem ℤ)
  let g := (u.fst.fst.snd.fst.get u.fst.snd).snd
  exact Fixed.left.fst.fst.payScan (Fixed.int 0).empty
    (u.snd.put (u.fst.snd.inc (.num 1)) ((u.snd.get u.fst.snd).plus g)) a h q

abbrev Pad := Script × Grid Bool × Mem ℤ

def coded (y : Pad) (k : ℕ) : Replace.Delayed.Item :=
  ((y.2.1 (tip y.1.cuts k), y.1.target (pt y.1.cuts k),
    y.2.2 (pt y.1.cuts (k+1)) - y.2.2 (pt y.1.cuts k)),
    tab 0 y.1.width (fun i => y.2.2 (y.1.1.atCell k i) - y.2.2 (pt y.1.cuts k)))

theorem paid_coded (a : ι → Pad × ℕ) :
    Paid F a (fun i => coded (a i).1 (a i).2) (fun i => ((a i).1.1.width:ℝ)+1) := by
  have h : Budget (fun i => ((a i).1.1.width:ℝ)+1) := fun _ => by simp
  let u := Fixed.var (F:=F) (X:=Pad × ℕ)
  let w := u.fst.fst.fst
  let d := w.snd.fst.snd
  let l := (d.get u.snd).snd
  let r := (d.get (u.snd.inc (.num 1))).snd
  let h₀ := u.fst.snd.fst.get (r.dec (.num 1))
  let h₁ := (u.fst.fst.snd.fst.get l).fst
  let c := u.fst.snd.snd
  let h₂ := (c.get r).minus (c.get l)
  let v := Fixed.var (F:=F) (X:=(Pad × ℕ) × ℕ)
  let j := (v.fst.fst.fst.fst.snd.snd.get v.fst.snd).get v.snd
  let b := (v.fst.fst.fst.fst.snd.fst.snd.get v.fst.snd).snd
  let y := v.fst.fst.snd.snd
  exact ((h₀.pair (h₁.pair h₂)).paid a h).pair
    (w.fst.snd.payTab (.int 0) ((y.get j).minus (y.get b)) a h
      (fun _ => le_add_of_nonneg_right zero_le_one))

theorem paid_pad (a : ι → Pad) :
    Paid F a (fun i => tab (((fun _ => false),0,0),fun _ => 0) (a i).1.cuts.1
      (coded (a i))) (fun i => area (a i).1.cuts.1 (a i).1.width) := by
  let u := fun i => ((a i).1.width:ℝ)+1
  have h : Budget (fun i => area (a i).1.cuts.1 (a i).1.width) := fun _ => area_budget ..
  have q : Budget u := fun _ => by unfold u;simp
  have p₀ (i) : ((a i).1.cuts.1:ℝ)*u i ≤ ((1:ℕ):ℝ)*area (a i).1.cuts.1 (a i).1.width := by
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans (q i))
  let y := ((Fixed.bit (F:=F) (X:=Pad) false).empty.pair ((Fixed.int 0).pair (.int 0))).pair
    (Fixed.int 0).empty
  exact Paid.tabulate (n:=fun i => (a i).1.cuts.1) (f:=fun i => coded (a i)) h q 1 p₀
    Paid.input.fst.fst.snd.fst.fst (y.paid _ h) (paid_coded _)

/-! Combine bid, mask and delay scans into a single input for adaptive elimination. -/
theorem enough (s : Script) :
    1 ≤ s.1.rankBill ∧ (s.count:ℝ) ≤ s.1.rankBill ∧
    (s.cuts.1:ℝ) ≤ s.1.rankBill ∧ area s.cuts.1 s.width ≤ s.1.rankBill ∧
    charge s.1 ≤ s.1.rankBill := by
  unfold Sheet.rankBill Sheet.rankUnit charge Sheet.total area
  change 1 ≤ _ ∧ (s.1.count:ℝ) ≤ _ ∧ (s.1.plan.1:ℝ) ≤ _ ∧
    (((s.1.plan.1:ℝ)+1)*((s.1.span:ℝ)+1)) ≤ _ ∧ _
  push_cast
  have b : 0 ≤ (s.1.plan.1:ℝ)*s.1.count := by positivity
  have v : 0 ≤ (s.1.plan.1:ℝ)*s.1.span := by positivity
  have c := Nat.cast_nonneg (α:=ℝ) s.1.span
  have d := Nat.cast_nonneg (α:=ℝ) s.1.count
  have e := Nat.cast_nonneg (α:=ℝ) s.1.plan.1
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem paid_ranks (a : ι → Script) (e : ∀ i, Correct (a i).1) :
    Paid F a (fun i => (a i).ranks) (fun i => (a i).1.rankBill) := by
  have h : Budget (fun i => (a i).1.rankBill) := fun i => (enough _).1
  let q := Fixed.var (F:=F) (X:=Table × Grid ℤ)
  let w := Fixed.var (F:=F) (X:=(Table × Grid ℤ) × ℕ)
  let j := w.fst.snd.get (w.fst.fst.snd.get w.snd).snd
  have r := Paid.input (F:=F) (a:=a) (T:=fun i => (a i).1.rankBill)
  exact (r.fst.snd.fst.pair (r.fst.seq (Sheet.paid_ranks _ e))).seq
    (q.fst.fst.payTab (Fixed.int 0).empty j _ h (fun i => (enough _).2.2.1))

theorem paid_task (a : ι → Script × Grid F) (e : ∀ i, Correct (a i).1.1) :
    Paid F a (fun i => (a i).1.task (a i).2) (fun i => (a i).1.1.rankBill) := by
  have h : Budget (fun i => (a i).1.1.rankBill) := fun i => (enough _).1
  have r := Paid.input (F:=F) (a:=a) (T:=fun i => (a i).1.1.rankBill)
  have u := r.fst.fst.seq ((paid_masks _).mono (fun i => (enough (a i).1).2.2.2.2))
  have c := r.fst.seq (paid_clock _ h (fun i => (enough (a i).1).2.1))
  have t := (r.fst.pair (u.pair c)).seq ((paid_pad _).mono (fun i => (enough (a i).1).2.2.2.1))
  have v := r.fst.fst.snd.fst.fst.pair
    (r.fst.fst.fst.snd.pair (t.pair (r.fst.seq (paid_ranks _ e))))
  exact v.pair ((r.fst.snd.snd.pair ((Fixed.bit false).empty.paid _ h)).pair r.snd)

end Script
end

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
