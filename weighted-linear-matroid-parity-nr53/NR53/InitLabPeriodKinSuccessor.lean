import NR53.InitLabPeriodMotorEndCharge
import NR53.LapwingSelectiveTravel
import NR53.LapwingRelayResume
import NR53.LapwingCycleRunSolve

/-! The updated costs, stop classification and saved motor are reassembled by a fixed projection of the terminal report. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound

section
open Phase Forest
namespace Turn
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {δ : ℝ} {k K : ℕ} {e : Stock.Engine F k δ}
  {M j H N rank n t : ℕ} {ι : Type*}
namespace Driver
variable {D : Driver F ι} {Link : ι → ι → Prop} {a : ℕ → ι} {i j' : ι}
open Snapshot Stock Stock.Meter NR53.Interval
variable {u d p h : ℕ} {A : Mat F d p} {base c : Fin p → ℤ} {Z E J : Selection p}
  {before : ι → Snapshot d p h} {prices : ι → Prices d h} {counts : ι → NR53.Counts}
  {Y : Snapshot d p h} {last : NR53.Counts} {P₀ R₀ : ℝ}
variable {l o : ι}

abbrev Terminal (F : Type) := (Proposal F × Bool) × Mem ℕ × ℕ × Motor.State

def stamp (x : Terminal F) (a : Mem ℤ) :=
  (Motor.departure x.2.2.2 x.1.1.1.2.2 a,Motor.leave x.1.1.1.2.2 x.1.2)

theorem fixed_stamp : Fixed F (fun x : Terminal F × Mem ℤ => stamp x.1 x.2) := by
  have t := Fixed.var (F:=F) (X:=Terminal F × Mem ℤ)
  exact ((t.fst.snd.snd.snd.pair
    (t.fst.fst.fst.fst.snd.snd.pair t.fst.fst.snd)).pair t.snd).seq Motor.fixed_departure

theorem stamp_size (y : Motor.Size (D.state i) u N) (e : Stock.Engine F k δ) (a : Mem ℤ) :
    Motor.Size (stamp (D.ending e i) a).1 u N :=
  (y.next (D.reply e i)).departure _ _

/-! A terminal search may be followed by any restored optimal basis agreeing on the visible window. -/
structure Release (D : Driver F ι) (e : Stock.Engine F k δ)
    (u t : ℕ) (A : Mat F d p) (base c : Fin p → ℤ)
    (Z E : Selection p) (X Y : Snapshot d p h) (last : NR53.Counts) (i : ι) : Prop where
  scale : (D.x i).scale = u
  landing : Motor.Landing A base u (D.state i) X (D.width i)
    (D.reply e i) ((D.reachedTurn i).charges e) Y.chosen Y.live E Y last
  call : ∃ J, SearchStep k u t A c (D.priceAt d h i) Z E X.chosen X.live J Y.live
    (D.reachedTurn i).request ((D.reachedTurn i).charges e)
  live : ((D.reachedTurn i).reversal e).live = Y.live.card

theorem release_of_landing {R : Selection p} {S : Selection d} {X : Snapshot d p h}
    (scale : (D.x i).scale = u)
    (l : Motor.Landing A base u (D.state i) X (D.width i)
      (D.reply e i) ((D.reachedTurn i).charges e) R S E Y last)
    (call : SearchStep k u t A c (D.priceAt d h i) Z E X.chosen X.live J S
      (D.reachedTurn i).request ((D.reachedTurn i).charges e))
    (live : ((D.reachedTurn i).reversal e).live = S.card) :
    D.Release e u t A base c Z E X Y last i := by
  refine ⟨scale,?_,⟨J,?_⟩,?_⟩
  · rw [l.chosen,l.live]
    exact l
  · rw [l.live]
    exact call
  rw [l.live]
  exact live

def exitCharge (D : Driver F ι) (e : Stock.Engine F k δ) (i : ι) :=
  Motor.lastCharge (D.reply e i).2.1 (D.permit e i)

/-! The same driver execution pays for its terminal search, numerical motion and any threshold observation. -/
theorem Journey.settlement
    (r : D.Journey e K M N rank H Link a n)
    (b : D.Balance e Link u t A base c Z E before (D.priceAt d h) counts)
    (pk : 32 ≤ k) (uk : 0 < u) (sm : u^5 ≤ t) (lg : t ≤ u^8)
    (zero : (D.x (a 0)).kit.tick = 0)
    (z : D.Release e u t A base c Z E (before (a n)) Y last (a n)) :
    Tally A base δ u M P₀ R₀ (before (a 0)) Y (total counts last a n) (D.exitCharge e (a n))
      (D.bill a k δ M n + P₀ + D.j (a n)*R₀) := by
  obtain ⟨J,h⟩ := z.call
  refine r.tally b pk uk sm lg zero z.scale h z.landing.history z.landing.area ?_ ?_
  · rw [b.charge]
    exact z.landing.credit
  intro l _ e₀
  exact z.landing.exit_paid z.scale uk z.live l e₀

/-! After recording the result, branch on the same bit as the outer accounting. -/
section
variable {X : Snapshot d p h}
variable (y : D.Release e u t A base c Z E X Y last i)

include y

theorem Release.stays (full : Completed A J ∅) (r : 0 < u)
    (x : Mem ℤ) (f : ∀ j : Fin p, x j.val = markedCost base Y.marks j)
    (v : (stamp (D.ending e i) x).2 = false) :
    D.exitCharge e i = 0 ∧ ∃ w, Motor.Position A base u (stamp (D.ending e i) x).1 Y w := by
  have l : Motor.leave (D.reply e i).2.1 (D.permit e i) = false := v
  refine ⟨ite_eq_right (Bool.eq_false_iff.mp l),?_⟩
  rw [permit,y.scale] at l
  exact y.landing.stays full r l x f

theorem Release.stops (full : Completed A J ∅) (r : 0 < u) (x : Mem ℤ)
    (v : (stamp (D.ending e i) x).2 = true) :
    D.exitCharge e i = 1 ∧ ((D.reachedTurn i).charges e).2.2 = false ∧
      Y.Ready A base ∧ Motor.Header (stamp (D.ending e i) x).1 Y ∧
      (Y.live.card < u^5 ∨ separate (stamp (D.ending e i) x).1.1 = true) := by
  have l : Motor.leave (D.reply e i).2.1 (D.permit e i) = true := v
  refine ⟨ite_eq_left l,?_⟩
  rw [permit,y.scale] at l
  exact y.landing.stops full r l x

end

/-! Internal counts are analytical witnesses. The links and executable fields agree with the driver even when several bases are optimal. -/
theorem Transfer.new_count {other : ι → NR53.Counts}
    (r : D.Transfer e u t A base c Z E before counts i l)
    (q : counts i = other i) :
    D.Transfer e u t A base c Z E before other i l := by
  obtain ⟨R,T,x,y⟩ := r.landing
  exact ⟨r.go,r.turn,r.state,r.position,R,T,q ▸ x,y⟩

theorem connected
    (sz : ∀ i, Motor.Size (D.state i) (D.x i).scale N)
    (rd : ∀ i, Checkpoint e (D.x i) K M N (D.j i) rank H (D.fee i) (D.cut i) (D.width i))
    (j : ∀ i, D.j i = surcharge ((D.reachedTurn i).charges e))
    (tr : ∀ i, D.go e i = true →
      ∃ q l, D.Transfer e u t A base c Z E before (fun _ => q) i l) :
    ∃ counts, ∃ Link : ι → ι → Prop,
      D.Sound e K M N rank H Link ∧
      D.Balance e Link u t A base c Z E before (D.priceAt d h) counts := by
  classical
  let counts := fun i => if v : D.go e i = true then (tr i v).choose else NR53.Counts.zero
  let Link := D.Transfer e u t A base c Z E before counts
  refine ⟨counts,Link,⟨sz,rd,?_⟩,balance_of_transfers j (fun _ _ q => q)⟩
  intro i h
  obtain ⟨l,r⟩ := (tr i h).choose_spec
  refine ⟨l,r.next,r.new_count ?_⟩
  simp only [counts,dite_eq_left h]

end Driver
end Turn
end

/-! Numerical simplification and changes of optimal basis leave singleton prices intact. -/
namespace Motor
open Finset Phase Forest Locations
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T₀ : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable {w : ℕ} {Z : Selection p} {T : Selection d} {E R : Selection p}
  {sig : Stock.Ticket} {b₀ : NR53.Counts}
open Stock NR53.Interval
variable {W : Snapshot d p h} {q B : NR53.Counts} {τ : ℕ}

theorem Landing.singletons (r : Landing A c u s Y w b sig R T E W q) :
    W.dual.price = (path s d h b.1).price := by
  cases g : b.2.1 with
  | false => rw [r.outcome.short g]; rfl
  | true =>
    cases p : sig.2.2 with
    | true => rw [r.fixed p]
    | false =>
      have v := (r.outcome.finished g p).2.1
      rw [← v.dual,State.finished g (r.trial.flags.retry.trans p)]
      rfl

theorem quiet {κ t : ℕ} {D : Prices d h} {z : NR53.Interval.Request F}
    (j : SearchStep κ u t A c D Z E J S R T z sig)
    (v : sig.2.1 = false) (a : u^5 ≤ t) (l : mismatch J Z E < u^8) :
    mismatch R Z E < u^8 := by
  by_cases h : T.card < S.card
  · exact lt_of_not_ge fun b => Bool.noConfusion
      (v.symm.trans (j.flags.watch.mpr ⟨h,rfl,a,b⟩))
  rw [j.idle h]
  exact l

end Motor

end Bound

/-! An internal period position pairs its charged driver state with the current mathematical snapshot and the operating archive. -/
section
open Finset Wedge Wedge.Spin Spin.Deferred Ordinary Substitute.Pool NR53.Interval
open scoped Classical
namespace Bound
variable {F : Type} [Field F] [DecidableEq F]
  {V : Type} [Fintype V] [DecidableEq V] {n d m h : ℕ} [NeZero n]
  {o : Ledger.Atlas F V n d m} {A : Mat F d m} {c : Fin m → ℤ}
  {Z E J R S : Selection m} {T : Selection d} {opt : ℕ × ℕ × Bool}
  {δ : ℝ} {k K M N rank H : ℕ} {e : Stock.Engine F k δ}

section

structure Kin (o : Ledger.Atlas F V n d m) (A : Mat F d m) (c : Fin m → ℤ)
    (Z E : Selection m) (opt : ℕ × ℕ × Bool) (δ : ℝ) (k K M N rank H h : ℕ) where
  turn : Turn F
  motor : Motor.State
  before : Snapshot d m h
  width : ℕ
  count : ℕ
  answer : Answer
  position : Motor.Position A c opt.1 motor before width
  rows : chosen d answer.2 = before.live
  marks : before.marks = Z
  near : mismatch before.chosen Z (E ∩ o.visible) < opt.1^8
  op : Operating o A (markedCost c Z) before.dual before.chosen count answer Z E opt turn
    δ k K M N rank H
  reserve : count + before.live.card + 1 ≤ 64*opt.1^12
  size : Motor.Size motor opt.1 N

namespace Kin
variable (x : Kin o A c Z E opt δ k K M N rank H h)

def turnAt := x.turn.runChosen x.motor.feesAt x.width
def price := Motor.path x.motor d h (x.turn.steps x.width)
def reply (e : Stock.Engine F k δ) := x.turn.feedback e x.motor.feesAt x.width
def result (e : Stock.Engine F k δ) := (x.turnAt.reversal e).answer
def after (e : Stock.Engine F k δ) := chosen d (x.result e).2
def ticket (e : Stock.Engine F k δ) := x.turnAt.charges e

theorem scale : x.turn.scale = opt.1 := by
  change x.turn.params.2.2.2.1 = opt.1
  rw [x.op.params]

theorem paramRows : chosen d x.turn.params.2.2.1.2 = x.before.live := by
  rw [x.op.params]
  exact x.rows

include x in
theorem rows_bound : d ≤ opt.1^12 := by
  rw [← x.position.course.dimensions.1]
  exact x.size.rows

end Kin

end

/-! Conditions common to all calls and the search certified at an actual arrival or clock interruption. -/
namespace Kin
variable {x y : Kin o A c Z E opt δ k K M N rank H h} {q : NR53.Counts} {Y : Snapshot d m h}

structure CanRun (A : Mat F d m) (E : Selection m) (opt : ℕ × ℕ × Bool) (δ : ℝ) : Prop where
  full : ∃ J, Completed A J ∅
  covered : ∃ S, Controlled A S ∧ ∀ j, j ∈ E ∨ j ∈ S
  medium : opt.1^5 ≤ opt.2.1
  small : opt.2.1 ≤ opt.1^8
  sub : SubtreeEstimate δ

structure Certified (x : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ)
    (J : Selection m) : Prop where
  running : Operating o A (markedCost c Z) x.price x.before.chosen x.count x.answer
    Z E opt x.turnAt δ k K M N rank H
  motion : Turn.Passage x.turn x.motor.feesAt x.motor.cutoff x.width N
  call : CertifiedCall o A (markedCost c Z) x.price x.before.chosen x.count x.answer
    Z E opt x.turnAt e K M N rank H J

theorem travel (x : Kin o A c Z E opt δ k K M N rank H h) (s : SubtreeEstimate δ)
    (e : Stock.Engine F k δ) :
    Operating o A (markedCost c Z) x.price x.before.chosen x.count x.answer
      Z E opt x.turnAt δ k K M N rank H ∧
    Turn.Passage x.turn x.motor.feesAt x.motor.cutoff x.width N := by
  have r := x.position.travel
  have b := x.op
  rw [← r.start] at b
  refine b.travel (Z₀:=Motor.chosenSites x.motor d) ?_ ?_ ?_ ?_ ?_ r.le r.zero x.rows_bound s e
  · rw [x.rows]; exact r.dec
  · rw [x.rows]; exact r.plus
  · simpa only [x.rows,x.marks] using r.feas
  · simpa only [x.rows,x.marks] using r.inside
  simpa only [x.rows,x.marks] using r.finish

theorem certify (x : Kin o A c Z E opt δ k K M N rank H h) (v : CanRun A E opt δ)
    (e : Stock.Engine F k δ) : ∃ J, x.Certified e J := by
  obtain ⟨b,t⟩ := x.travel v.sub e
  obtain ⟨S,j,r⟩ := v.covered
  obtain ⟨J,g⟩ := b.certify j r (fun _ => x.near) v.sub e
  exact ⟨J,b,t,g⟩

/-! The request, live mask, and surcharge of the executable driver are all projections of the certified call. -/
def driver (e : Stock.Engine F k δ) : Turn.Driver F (Kin o A c Z E opt δ k K M N rank H h) :=
  ⟨Kin.turn,Kin.motor,Kin.width,fun x => Stock.surcharge (x.ticket e)⟩

theorem Certified.step (g : x.Certified e J) :
    Stock.SearchStep k opt.1 opt.2.1 A (markedCost c Z) x.price Z (E ∩ o.visible)
      x.before.chosen x.before.live J (x.after e) x.turnAt.request (x.ticket e) := by
  have z := g.call.step
  rw [x.rows] at z
  exact z

theorem Certified.check (g : x.Certified e J) :
    Turn.Checkpoint e x.turn K M N (Stock.surcharge (x.ticket e)) rank H
      x.motor.feesAt x.motor.cutoff x.width :=
  ⟨g.motion,g.call.search,g.call.space,g.call.valid,g.call.price⟩

theorem Certified.current (g : x.Certified e J) :
    Feasible A (markedCost c Z) x.price J (x.after e) := by
  apply Feasible.exchange _ g.step.out
  have v : Feasible A (markedCost c x.before.marks) x.price x.before.chosen x.before.live :=
    x.position.elapse (min_le_left _ _)
  rw [x.marks] at v
  exact v

theorem Certified.landing (g : x.Certified e J) (v : CanRun A E opt δ)
    (f : Feasible A (markedCost c Z) x.price R (x.after e))
    (b : R ∩ o.visible = J ∩ o.visible) :
    ∃ Y q, Motor.Landing A c opt.1 x.motor x.before x.width (x.reply e) (x.ticket e)
      R (x.after e) (E ∩ o.visible) Y q := by
  obtain ⟨_,h⟩ := v.full
  apply Motor.Trial.close _ h
  refine x.position.judged (e:=e) (z:=x.turnAt.request) x.paramRows rfl ?_ v.medium ?_ b
  · rw [x.marks]
    exact g.step
  rw [x.marks]
  exact f

/-! The numerical guard chooses exactly the old endpoint for a retry or the next positive width. -/
abbrev Routed (x : Kin o A c Z E opt δ k K M N rank H h)
    (e : Stock.Engine F k δ) (J : Selection m) (Y : Snapshot d m h) (q : NR53.Counts) :=
  Motor.Landing A c opt.1 x.motor x.before x.width (x.reply e) (x.ticket e)
    J (x.after e) (E ∩ o.visible) Y q

theorem continuing (b : (driver e).go e x = true) :
    x.motor.permit (x.reply e) opt.1 = true ∧ (x.reply e).2.1 = true ∧
    (x.ticket e).2.1 = false := by
  have p := Turn.proceed_iff.mp b
  have l : x.motor.permit (x.reply e) x.turn.scale = true := p.1
  rw [x.scale] at l
  exact ⟨l,p.2.1,p.2.2.1⟩

theorem follow (v : CanRun A E opt δ) (b : (driver e).go e x = true)
    (l : x.Routed e J Y q) :
    Y.marks = Z ∧ ∃ j, Motor.Position A c opt.1 (x.motor.next (x.reply e)) Y j := by
  obtain ⟨_,f⟩ := v.full
  obtain ⟨p,m,z⟩ := continuing b
  obtain ⟨j,y,_⟩ := l.follow m z f x.op.bounds.positive p
  refine ⟨?_,j,y⟩
  rw [l.mark,ite_eq_right (Bool.eq_false_iff.mp z),x.marks]

theorem Certified.nearby (g : x.Certified e J) (v : CanRun A E opt δ)
    (b : (driver e).go e x = true) (l : x.Routed e J Y q) :
    mismatch Y.chosen Z (E ∩ o.visible) < opt.1^8 := by
  rw [l.chosen]
  exact Motor.quiet g.step (continuing b).2.2 v.medium x.near

/-! Synchronize the next physical call with the simplified price tree and the surviving rows. -/
set_option maxHeartbeats 1200000 in
theorem Certified.resume (g : x.Certified e J)
    (l : x.Routed e J Y q) (a : Y.marks = Z) (m : 0 < Y.live.card) :
    ∃ (l' : Answer) (κ : ℕ), chosen d l'.2 = Y.live ∧ κ + Y.live.card + 1 ≤ 64*opt.1^12 ∧
      Operating o A (markedCost c Z) Y.dual Y.chosen κ l' Z E opt
        (x.turn.afterCall e x.motor.feesAt x.width) δ k K M N rank H := by
  have u : x.count + (chosen d x.answer.2).card + 1 ≤ 64*opt.1^12 := by
    rw [x.rows]
    exact x.reserve
  have p : 0 < (x.turnAt.reversal e).live := by
    rw [g.call.live_eq]
    rw [l.live] at m
    exact m
  have f : Feasible A (markedCost c Z) Y.dual J (x.after e) := by
    rw [← l.chosen,← l.live]
    have y := l.prepared.valid
    unfold Snapshot.valid at y
    rw [a] at y
    exact y
  have z : Y.dual.price = x.price.price := l.singletons
  obtain ⟨l',κ,h,e₀,n⟩ := g.running.resume u g.call p f (fun i _ => congrFun z i)
  refine ⟨l',κ,h.trans l.live.symm,?_,?_⟩
  · rw [← h.trans l.live.symm]
    exact e₀
  rw [l.chosen]
  exact n

end Kin

end Bound
end

end NR53.Branched.Rescan.Period
