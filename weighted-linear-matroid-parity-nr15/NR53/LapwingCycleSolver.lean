import NR53.LapwingCycleStep
import NR53.RobinMaskTest
import NR53.InitLabPeriodRepeatLoop

/-! The first stop is defined only through actual sequences of the period procedure. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}
variable {H : ℕ} {opening repair : ℕ → ℕ → ℝ}
  {s t : Frame i} {j : ℕ}

namespace Runner
variable (r : Runner F δ H opening repair) (i : Call F)

def atTime : ℕ → Frame i
  | 0 => initial i
  | n+1 => (r.apply i (atTime n)).1

def flag (j : ℕ) := (r.apply i (r.atTime i j)).2.1
def rate (j : ℕ) := (r.apply i (r.atTime i j)).2.2

def Reach (j : ℕ) := ∀ k < j, r.flag i k = false

structure Track (j : ℕ) : Prop where
  present : Active (r.atTime i j)
  moving : (r.atTime i j).snap.todo = (view i.x i.b).todo → (r.atTime i j).motor.moving = true
  tally : ∃ cnt, Windows i.u cnt j 0 ∧
    Tally i.x.1.matrix i.c δ i.u (H*i.N) (opening i.u i.N) (repair i.u i.N)
      (view i.x i.b) (r.atTime i j).snap cnt 0 (∑ k ∈ range j, r.rate i k)

theorem one (a : Active (r.atTime i j)) :
    Passage δ (H*i.N) (opening i.u i.N) (repair i.u i.N)
      (r.atTime i j) (r.atTime i (j+1)) (r.flag i j) (r.rate i j) :=
  r.correct i _ a

/-! Before a stop, both accounting records come from the same concatenated history. -/
theorem track (a : r.Reach i j) : r.Track i j := by
  induction j with
  | zero =>
    refine ⟨initial_active i,fun _ => rfl,NR53.Counts.zero,by simp [Windows],?_⟩
    rw [sum_range_zero]
    exact Tally.start i.mid.ready.valid
  | succ j ih =>
    have b := ih (fun k h => a k (Nat.lt_succ_of_lt h))
    have y := r.one i b.present
    have z := a j (Nat.lt_succ_self j)
    obtain ⟨v,h,g⟩ := b.tally
    obtain ⟨v',h',g'⟩ := y.paid
    rw [z] at h' g'
    refine ⟨y.resume z,?_,_,h.add h',?_⟩
    · intro e
      have l := Stock.Meter.nonincreasing g.history
      have m := Stock.Meter.nonincreasing g'.history
      exact (y.strict (b.moving (by omega)) (by omega)).2
    rw [sum_range_succ]
    exact g.add g'

theorem bound (a : r.Reach i j) : j ≤ limit i.u := by
  obtain ⟨_,u,h⟩ := (r.track i a).tally
  exact limit_ok u h.history

theorem stops : ∃ n, r.flag i n = true := by
  by_contra! bad
  have v : r.Reach i (limit i.u + 1) := by
    intro k _
    exact Bool.eq_false_iff.mpr (bad k)
  exact (Nat.not_succ_le_self _) (r.bound i v)

/-! A run without strict progress could never signal its final exit. -/
def last := Nat.find (r.stops i)

theorem stopped : r.flag i (r.last i) = true := Nat.find_spec (r.stops i)

theorem access (h : j ≤ r.last i) : r.Reach i j := by
  intro k a
  exact Bool.eq_false_iff.mpr (Nat.find_min (r.stops i) (a.trans_le h))

theorem last_le : r.last i ≤ limit i.u := r.bound i (r.access i le_rfl)

def endFrame := r.atTime i (r.last i + 1)
def answer := (r.endFrame i).board
def bill := ∑ k ∈ range (r.last i+1), r.rate i k

theorem result : Result i.x i.c i.u i.N (H*i.N) δ (opening i.u i.N) (repair i.u i.N)
    i.b (r.answer i) (r.bill i) := by
  have b := r.track i (r.access i le_rfl)
  have y := r.one i b.present
  have z := r.stopped i
  have f := y.exit z
  obtain ⟨v,h,g⟩ := b.tally
  obtain ⟨v',h',g'⟩ := y.paid
  rw [z] at g'
  refine ⟨f.good,f.exit,?_,?_⟩
  · unfold answer endFrame
    rw [f.readback]
    have l := Stock.Meter.nonincreasing g.history
    have m := Stock.Meter.nonincreasing g'.history
    by_contra! e
    have a := (y.strict (b.moving (by omega)) (by omega)).1
    rw [z] at a
    contradiction
  · unfold answer endFrame bill
    rw [f.readback,sum_range_succ]
    exact ⟨_,g.add g'⟩

end Runner

/-! Read only the dimension header, masks, tree and exposed table, then recover fees cell by cell. -/
theorem fixed_limit : Fixed F (fun x : Physical F => limit x.1.1.2.1.1) := by
  have t := (Fixed.var (F:=F) (X:=Physical F)).fst.fst.snd.fst.fst
  exact ((Fixed.num 30097).times (Stock.Cargo.fixed_power t 5)).times (t.times (.num 12))

theorem fixed_display_end : Fixed F (fun x : Physical F =>
    ((x.1.1.2.2.1,x.2.tree.2),x.1.2)) := by
  have t := Fixed.var (F:=F) (X:=Physical F)
  exact (t.fst.fst.snd.snd.fst.pair t.snd.fst.snd.snd.fst.snd).pair t.fst.snd

def loadFrame (x : Input F) (w : Mem ℤ) : Physical F :=
  let a := Forest.request x.1.1 x.1.2.1 w (x.1.2.2.1,x.2.1.2) x.2.2.1.2
  ((((x.1.1,x.1.2.1),(x.1.2.2.2,x.1.2.2.2^8),x.2.1.1,fun _ => true),x.2.2),a,0,true)

theorem fixed_load : Fixed F (fun x : Input F × Mem ℤ => loadFrame x.1 x.2) := by
  have t := Fixed.var (F:=F) (X:=Input F × Mem ℤ)
  have a := t.fst.fst
  have z := t.fst.snd
  have d := a.fst.pair a.snd.fst
  have u := a.snd.snd.snd
  have j := d.pair (t.snd.pair ((a.snd.snd.fst.pair z.fst.snd).pair z.snd.fst.snd))
  have k := d.pair ((u.pair (Stock.Cargo.fixed_power u 8)).pair
    (z.fst.fst.pair (Fixed.bit true).empty))
  exact (k.pair z.snd).pair (j.pair ((Fixed.num 0).pair (.bit true)))

theorem start_paid {A : Call F → ℝ} (b : Budget A)
    (h : ∀ i, (i.x.1.pairs : ℝ) ≤ A i) :
    Paid F Call.read (fun i : Call F => (initial i).read) A := by
  have t := Paid.input (F:=F) (a:=@Call.read F _ _) (T:=A)
  have j := (t.fst.snd.fst.pair t.snd.snd).seq
    (paid_fees (fun i : Call F => i.x.1.pairs) (fun i => Feed.thin i.b.2) b h)
  exact (t.pair j).thenFixed fixed_load b

/-! Both the initial scan and unused iterations are covered by the very first period. -/
namespace Runner
variable (r : Runner F δ H opening repair) (i : Call F)

theorem enough (h : j ≤ r.last i) : 1 ≤ r.rate i j :=
  (r.one i (r.track i (r.access i h)).present).funds

theorem upfront : r.rate i 0 ≤ r.bill i := by
  apply single_le_sum (f:=r.rate i) _ (mem_range.mpr (Nat.succ_pos _))
  exact fun k a => zero_le_one.trans (r.enough i (Nat.le_of_lt_succ (mem_range.mp a)))

theorem budget : Budget r.bill :=
  fun i => (r.enough i (Nat.zero_le _)).trans (r.upfront i)

theorem reserve : (↑(limit i.u+i.N : ℕ) : ℝ) ≤ r.bill i :=
  (r.one i (j:=0) (initial_active i)).reserve.trans (r.upfront i)

theorem cap_paid :
    Repetition.fee (r.last i) (limit i.u) (r.rate i) ≤ (↑(2:ℕ) : ℝ) * r.bill i := by
  have a := r.reserve i
  rw [Nat.cast_add] at a
  change (limit i.u:ℝ) + r.bill i ≤ _
  rw [Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α:=ℝ) i.N]

theorem input_paid : Paid F Call.read (fun i : Call F => (r.atTime i 0).read) r.bill := by
  apply start_paid r.budget
  intro i
  apply le_trans _ (r.reserve i)
  have h := i.mid.scope.count
  exact Nat.cast_le.mpr (by omega)

/-! Compile each repetition through the same pass including the one that signals termination. -/
def tape (j : ℕ) := (r.atTime i j).read
def after (j : ℕ) := r.tape i (j+1)

def visit (a : Repetition.Calls r.last) : Visit F :=
  ⟨a.1, r.atTime a.1 a.2.val,
    (r.track a.1 (r.access a.1 (Nat.le_of_lt_succ a.2.isLt))).present⟩

theorem flag_test (h : j ≤ r.last i) :
    (!r.flag i j) = decide (j < r.last i) := by
  rcases h.eq_or_lt with e|l
  · subst j
    simp [r.stopped i]
  rw [r.access i le_rfl j l]
  simp [l]

theorem priced : Repetition.Priced F r.tape r.after r.last r.rate
    (fun i => logFactor (H*i.N)) := by
  refine (r.program.pull r.visit).congr ?_
  intro a
  exact Prod.ext (r.flag_test a.1 (Nat.le_of_lt_succ a.2.isLt)) rfl

theorem closed :
    Paced F (fun i => r.tape i 0) (fun i => (r.endFrame i).read) r.bill
      (fun i => logFactor (H*i.N)) := by
  have b : Budget (fun i => Repetition.fee (r.last i) (limit i.u) (r.rate i)) :=
    fun i => (r.enough i (j:=0) (Nat.zero_le _)).trans (Repetition.initial_le (fun _ a => r.enough i a))
  have t := Paced.input (F:=F) (a:=fun i => r.tape i 0)
    (T:=fun i => Repetition.fee (r.last i) (limit i.u) (r.rate i)) (Q:=fun i => logFactor (H*i.N))
  have a := r.priced.loop (fun i _ h => r.enough i h) r.last_le (t.thenFixed fixed_limit b)
  exact a.fst.grow 2 r.cap_paid

theorem program_end :
    Paced F Call.read (fun i => display (r.answer i)) r.bill
      (fun i => logFactor (H*i.N)) :=
  ((r.input_paid.paced _).seq r.closed).thenFixed fixed_display_end r.budget

end Runner

/-! The outer algorithm need only account for the charged periods on each scale. -/
structure Rates (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (H : ℕ)
    (opening repair : ℕ → ℕ → ℝ) where
  e : ℕ
  p : ℝ
  q : ℝ
  space : 0 < H
  open_pos : 0 ≤ p
  fix_pos : 0 ≤ q
  first : ∀ i : Call F, 0 ≤ opening i.u i.N ∧
    opening i.u i.N ≤ p * Stock.Meter.price δ i.u (H*i.N) 15 e
  second : ∀ i : Call F, 0 ≤ repair i.u i.N ∧
    repair i.u i.N ≤ q * Stock.Meter.price δ i.u (H*i.N) 16 e

def Runner.solver (r : Runner F δ H opening repair) (v : Rates F δ H opening repair) :
    Solver F δ :=
  ⟨H,v.e,v.p,v.q,opening,repair,r.answer,r.bill,v.space,v.open_pos,v.fix_pos,v.first,v.second,
    r.result,fun i => zero_le_one.trans (r.budget i),r.program_end⟩

end NR53.Branched.Rescan.Outer.MiddleRun
