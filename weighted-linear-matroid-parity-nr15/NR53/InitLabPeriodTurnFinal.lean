import NR53.InitLabPeriodTurnData
import NR53.InitLabPeriodReverseRates
import NR53.InitLabPeriodDualCharge
import NR53.TieLabStockRates
import NR53.InitLabPeriodReverseSearch

/-! Construct a launch from the projected kit and read the answer, distance and all branch tests from the same charged search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}

structure Rated (e : Stock.Engine F k δ) (a : Turn F) (K M j : ℕ) : Prop where
  search : Stock.Rated e a.launch a.kit.saved K M j
  positive : 0 < a.scale
  ambient : 0 < M
  rows : a.settings.1.1 ≤ M
  pairs : a.settings.1.2 ≤ M

theorem Rated.funds (h : 0 < δ) (q : Rated e a K N₀ j₀) :
    1 ≤ a.cost k δ N₀ j₀ :=
  (Nat.one_le_cast.mpr q.ambient).trans (Stock.search_funds k h _ _ q.positive)

theorem paid_seen (e : Stock.Engine F k δ) (h : 0 < δ) (x : I → Turn F)
    (q : ∀ i, Rated e (x i) K (M i) (j i)) (Q : I → ℕ) :
    Paced F (source ∘ x) (fun i => (x i).seen e)
      (fun i => (x i).cost k δ (M i) (j i)) Q := by
  let W := fun i => (x i).cost k δ (M i) (j i)
  have b : Budget W := fun i => (q i).funds h
  have v := Paced.input (F:=F) (a:=source ∘ x) (T:=W) (Q:=Q)
  have y := v.snd.fst.pair ((v.fst.pair v.snd.snd.fst).thenFixed fixed_prepare b)
  have r := e.ticket_run (K:=K) (N:=M) (j:=j) h (launch ∘ x)
    (fun i => (x i).kit.saved) (fun i => (x i).kit.render.2.1) (settings ∘ x)
    (fun i => (q i).search) (fun i => (q i).positive) (fun i => (q i).ambient)
    (fun i => (q i).rows) (fun i => (q i).pairs) Q
  exact v.pair ((y.seq r).pair (v.fst.pair (v.snd.snd.snd.pair v.snd.snd.fst.fst)))

/-! The first ticket bit determines whether the reversal payload is live. Other outcomes expose the current or advanced kit and the unchanged log. -/
/-- The inactive portion of the output reuses existing handles. Only the first two fields
and the unchanged answer are read on this branch. -/
def park (h : Exchange F) (v : Ledger.Log F) (l : Answer) :=
  let b := h.1
  let z := b.saved.1.1.1
  let α : Addresses := ((0,0),b.addr.2)
  let y : Wave.Output F := (z.1.1.1.2,z.1.root,b.table.1)
  let w := ((y,α),(z,b.addr,b.depot.1.1.1.2.2.2),b.stock.virtual,b.addr.1)
  (h,v,α,l,0,w)

theorem fixed_park :
    Fixed F (fun p : Exchange F × Ledger.Log F × Answer => park p.1 p.2.1 p.2.2) := by
  have a := Fixed.var (F:=F) (X:=Exchange F × Ledger.Log F × Answer)
  have b := a.fst.fst
  have z := b.snd.snd.fst.fst.fst.fst
  have k := b.snd.snd.snd.fst
  have y := z.fst.fst.fst.snd.pair (z.fst.snd.pair b.snd.snd.snd.snd.fst)
  have g := ((Fixed.num 0).pair (.num 0)).pair k.snd
  have c := z.pair (k.pair b.fst.snd.fst.fst.fst.snd.snd.snd)
  have u := (y.pair g).pair (c.pair (b.snd.fst.snd.fst.snd.snd.fst.pair k.fst))
  exact a.fst.pair (a.snd.fst.pair (g.pair (a.snd.snd.pair ((Fixed.num 0).pair u))))

/-! The charged clock test and one complete period call. -/
def within (a : Turn F) : Bool := decide (a.kit.tick < a.scale^2)

theorem clock (x : I → Turn F) (e : Stock.Engine F k δ) (b : Budget T) (Q : I → ℕ) :
    Paced F (fun i => (x i).seen e) (within ∘ x) T Q := by
  have t := (Paced.input (F:=F) (a:=fun i => (x i).seen e) (T:=T) (Q:=Q)).fst
  have s := t.snd.snd.fst.snd.snd.snd.fst
  have p : Fixed F (fun y : ℕ × ℕ => decide (y.1 < y.2*y.2)) :=
    Fixed.var.fst.lt (Fixed.var.snd.times Fixed.var.snd)
  refine ((t.fst.fst.fst.fst.pair s).thenFixed p b).congr ?_
  intro i
  change decide ((x i).kit.tick < (x i).scale * (x i).scale) = within (x i)
  rw [within, pow_two]

/-! Treat a clock stop as a stationary exchange with the empty masks returned by the search. -/
/-- The final call uses the same reversal program to expose the file even if the
search selected the empty word. -/
def material (a : Turn F) (e : Stock.Engine F k δ) (go : Bool) :=
  if go then a.drop e else true

/-! Stop before starting a unit after the period expires. The endpoint test takes precedence when the last paid unit exhausts the width. -/
section
variable {w z i : ℕ}

abbrev Header (F : Type) := Exchange F × Settings × ProgramParams × Ledger.Log F
abbrev Demand (F : Type) := Header F × ℕ

def atStep (a : Turn F) : ℕ → Turn F
  | 0 => a
  | i+1 => (a.atStep i).rested

def steps (a : Turn F) (w : ℕ) :=
  min w ((a.scale^2 - a.kit.tick + 1) / 2)
def runTo (a : Turn F) (w : ℕ) := a.atStep (a.steps w)
def remaining (a : Turn F) (w : ℕ) := w - a.steps w
def arrived (a : Turn F) (w : ℕ) : Bool := decide (a.remaining w = 0)

theorem tick_at (a : Turn F) (i : ℕ) :
    (a.atStep i).kit.tick = a.kit.tick + 2*i := by
  induction i with
  | zero => simp [atStep]
  | succ i ih =>
    change (a.atStep i).kit.tick + 2 = _
    rw [ih]
    omega

theorem copied (a : Turn F) (i : ℕ) :
    (a.atStep i).1.2 = a.1.2 ∧ (a.atStep i).2 = a.2 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => exact ih

theorem scale_at (a : Turn F) (i : ℕ) :
    (a.atStep i).scale = a.scale := congrArg (fun t => t.2.1.2.2.2.1) (a.copied i).2

theorem done_time (a : Turn F) (w : ℕ) :
    (a.runTo w).kit.tick = a.kit.tick + 2*(a.steps w) := tick_at a _

theorem spends (a : Turn F) (w : ℕ) :
    a.steps w + a.remaining w = w := by unfold remaining steps;omega

theorem still_owed (h : a.arrived w = false) :
    0 < a.remaining w ∧ (a.runTo w).within = false := by
  rw [arrived,decide_eq_false_iff_not,remaining,steps] at h
  rw [within,decide_eq_false_iff_not,done_time,show (a.runTo w).scale = a.scale from scale_at a (a.steps w),
    remaining,steps]
  omega

theorem reaches_end (h : a.arrived w = true) :
    a.steps w = w ∧ a.runTo w = a.atStep w := by
  rw [arrived,decide_eq_true_eq] at h
  have t := a.spends w
  rw [h,add_zero] at t
  exact ⟨t,congrArg a.atStep t⟩

end

end Turn
end Bound

end NR53.Branched.Rescan.Period
