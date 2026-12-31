import NR53.TieLabLaneRegular
import NR53.WideLabRefill
import NR53.WindowOrdinary

/-! The two stationary print jobs fit a uniform envelope. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (y : Trip F) (v : I → Trip F) (p : 0 < δ)

section

def Trip.cap (δ : ℝ) := Guard.bill δ y.u y.N 0 (y.u^15)
def Trip.pause := logFactor y.N
def Trip.block := if y.u^4 < y.t then 1 else y.u^4
def Trip.grid := (Restart.grid y.frame,Restart.rank y.frame)
def Trip.seed := Restart.Wide.seed y.frame
def Trip.statement := (y.setting,Feed.thin y.before)

theorem Trip.block_pos : 0 < y.block := by
  unfold Trip.block
  split
  · exact Nat.one_pos
  exact pow_pos y.positive _

theorem Trip.initialPrinter (e : 0 < δ) :
    Guard.Print δ y.frame y.N (Guard.basic δ y.u y.N (y.u^15)) :=
  Guard.printed (Feed.at_start y.source y.source_room y.good.light y.good.depth)
    (Feed.same_mask y.setting y.before) (.refl y.source.valid.basis) e le_rfl y.room

include p
theorem Trip.cap_N : (y.N:ℝ) ≤ y.cap δ :=
  (Guard.enough_N y.positive p.le le_rfl).trans Guard.at_least

theorem Trip.cap_r : (y.x.1.rows:ℝ) ≤ y.cap δ := by
  have q := y.scope.count
  exact (Nat.cast_le.mpr (show y.x.1.rows ≤ y.N by omega)).trans (y.cap_N p)

theorem Trip.cap_p : (y.x.1.pairs:ℝ) ≤ y.cap δ := by
  have q := y.scope.count
  exact (Nat.cast_le.mpr (show y.x.1.pairs ≤ y.N by omega)).trans (y.cap_N p)

end

/-! Read cardinality and determine the block parameter by single-axis operations. -/
section

theorem trip_budget : Budget (fun i => (v i).cap δ) := fun _ => Guard.one

include p
theorem pay_t :
    Paid F (fun i => (v i).incoming) (fun i => (v i).t) (fun i => (v i).cap δ) := by
  have t := (Paid.input (F:=F) (a:=fun i => (v i).incoming) (T:=fun i => (v i).cap δ)).snd
  exact (t.fst.fst.pair t.snd.snd.fst.snd).seq
    (pay_card (fun i => (v i).x.1.rows) (fun i => (v i).b.2.1.2)
      (trip_budget v) (fun i => (v i).cap_r p))

theorem pay_statement :
    Paid F (fun i => (v i).incoming) (fun i => (v i).statement)
      (fun i => (v i).cap δ) := by
  let h := fun i => (v i).incoming
  have t := (Paid.input (F:=F) (a:=h) (T:=fun i => (v i).cap δ)).snd
  have size := t.fst.fst.pair t.fst.snd.fst
  have f := ((Fixed.bit true).empty (F:=F)).paid h (trip_budget v (δ:=δ))
  exact (size.pair ((t.fst.snd.snd.snd.pair (pay_t v p)).pair
    (t.snd.fst.fst.pair f))).pair t.snd.snd

theorem pay_block :
    Paid F (fun i => (v i).incoming) (fun i => (v i).block)
      (fun i => (v i).cap δ) := by
  have z := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have w := z.fst.seq (fixed_power 4)
  exact (pay_statement v p).fst.snd.fst.thenFixed
    ((w.lt z.snd).by_test (.num 1) w) (trip_budget v)

end

/-! Update the reduced prices from the marked set. -/
section

include p

theorem pay_charged :
    Paid F (fun i => (v i).incoming) (fun i => (v i).charged)
      (fun i => (v i).cap δ) := by
  have j := Fixed.var (F:=F) (X:=Port F)
  have k := Fixed.var (F:=F) (X:=Port F × ℕ)
  have l := k.fst.snd.snd.fst.fst.get k.snd
  have m := (k.fst.fst.get k.snd).minus (l.branch (.int 4) (.int 0))
  exact j.snd.fst.snd.fst.payTab (.int 0) m _ (trip_budget v) (fun i => (v i).cap_p p)

theorem pay_ask :
    Paid F (fun i => (v i).incoming) (fun i => (v i).ask)
      (fun i => (v i).cap δ) := by
  have t := (Paid.input (F:=F) (a:=fun i => (v i).incoming) (T:=fun i => (v i).cap δ)).snd
  have j := t.fst.snd.snd.fst.pair t.snd.fst.snd
  exact (t.fst.fst.pair t.fst.snd.fst).pair ((pay_charged v p).pair (j.pair t.snd.snd.fst.snd))

end

/-! Build the directory and read-only archive once at the beginning. -/
section

include p

theorem pay_frame :
    Paid F (fun i => (v i).incoming) (fun i => (v i).frame)
      (fun i => (v i).cap δ) :=
  (pay_statement v p).thenFixed (Feed.fixed_bare.seq Feed.fixed_frame) (trip_budget v)

theorem pay_initial :
    Paced F (fun i => (v i).incoming) (fun i => Restart.reducedOut (v i).frame)
      (fun i => (v i).cap δ) (fun i => (v i).pause) := by
  have z := fun i => (v i).initialPrinter p
  have q := Restart.paid_reducedOut p (fun i => (v i).frame) (fun i => (z i).supported)
  refine (pay_frame v p).into ((q.cap (fun i => (z i).depth)).grow 41020 (fun i => ?_))
  norm_num only [Nat.cast_ofNat]
  exact (z i).charge.trans (mul_le_mul_of_nonneg_left Guard.at_least (by norm_num))

theorem pay_seed :
    Paid F (fun i => (v i).incoming) (fun i => (v i).seed)
      (fun i => (v i).cap δ) := by
  have z := fun i => (v i).initialPrinter p
  have q := Restart.Wide.seed_paid p (fun i => (v i).frame) (fun i => (z i).supported)
  refine (pay_frame v p).seq (q.grow 41020 (fun i => ?_))
  norm_num only [Nat.cast_ofNat]
  exact (z i).charge.trans (mul_le_mul_of_nonneg_left Guard.at_least (by norm_num))

end

/-! Assemble the live block query and the retained pivot data. -/
section

def Trip.summary := (y.setting,y.start.1,y.start.2.1.2)
def Trip.direct := (Window.parts y.job,y.grid,y.block)
def Trip.trace := (Branched.tree y.job,Window.control (Window.destination y.issue))
def Trip.limited := (y.summary,y.trace.2)

include p
theorem pay_summary :
    Paced F (fun i => (v i).incoming) (fun i => (v i).summary)
      (fun i => (v i).cap δ) (fun i => (v i).pause) := by
  have t := (pay_statement v p).paced (fun i => (v i).pause)
  exact t.fst.pair (t.snd.fst.pair (pay_initial v p).fst.fst.snd)

theorem pay_direct :
    Paced F (fun i => (v i).incoming) (fun i => (v i).direct)
      (fun i => (v i).cap δ) (fun i => (v i).pause) := by
  have t := pay_initial v p
  exact (((pay_ask v p).paced _).pair t.fst.fst.fst).pair
    (t.snd.fst.pair ((pay_block v p).paced _))

end

/-! Execute the block displacement and pass its own compressed answer to the next job. -/
section

def Trip.basicTime (δ : ℝ) := Window.price δ y.job y.block
def Trip.due (δ : ℝ) := y.cap δ + y.basicTime δ
def Trip.arrival := (Branched.tree y.job,y.limited)

theorem Trip.covered (δ : ℝ) : 0 ≤ y.basicTime δ :=
  (zero_le_one.trans ((Branched.readyWork (fun _ : Unit => y.job)).budget ())).trans
    (Window.covered δ y.job y.block)

theorem Trip.due_left (δ : ℝ) : y.cap δ ≤ y.due δ :=
  le_add_of_nonneg_right (y.covered δ)

theorem Trip.due_right (δ : ℝ) : y.basicTime δ ≤ y.due δ :=
  le_add_of_nonneg_left (zero_le_one.trans Guard.one)

include p
theorem pay_arrival :
    Paced F (fun i => (v i).incoming) (fun i => (v i).arrival)
      (fun i => (v i).due δ) (fun i => (v i).pause) := by
  obtain ⟨W,_,q⟩ := Window.on_grid (X:=fun i => (v i).job)
    (V:=fun i => (v i).grid) (s₁:=fun i => (v i).block)
    (fun i => (v i).valid) (fun i => (v i).bounded) (fun i => (v i).block_pos) p
    (fun i => (v i).stored) (fun i => (v i).preference)
  have z := ((pay_direct v p).mono (fun i => (v i).due_left δ)).thenPaid
    (q.mono (fun i => (v i).due_right δ))
  have w := (pay_summary v p).mono (fun i => (v i).due_left δ)
  exact z.fst.pair (w.pair z.snd.fst)

end

end NR53.Branched.Rescan.Outer
