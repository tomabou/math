import NR53.InitLabPeriodKinSuccessor

/-! A genuine successor supplies the driver transfer, including its charged prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Wedge Wedge.Spin Spin.Deferred Ordinary Substitute.Pool NR53.Interval
open scoped Classical
namespace Bound
variable {F : Type} [Field F] [DecidableEq F]
  {V : Type} [Fintype V] [DecidableEq V] {n d m h : ℕ} [NeZero n]
  {o : Ledger.Atlas F V n d m} {A : Mat F d m} {c : Fin m → ℤ}
  {Z E J R S : Selection m} {T : Selection d} {opt : ℕ × ℕ × Bool}
  {δ : ℝ} {k K M N rank H : ℕ} {e : Stock.Engine F k δ}
namespace Kin
variable {x y : Kin o A c Z E opt δ k K M N rank H h} {q : NR53.Counts} {Y : Snapshot d m h}

set_option maxHeartbeats 1200000 in
theorem Certified.next (g : x.Certified e J) (v : CanRun A E opt δ)
    (b : (driver e).go e x = true) :
    ∃ q y, (driver e).Transfer e opt.1 opt.2.1 A c (markedCost c Z)
      Z (E ∩ o.visible) Kin.before (fun _ => q) x y := by
  obtain ⟨Y,q,l⟩ := g.landing v g.current rfl
  obtain ⟨a,j,m⟩ := follow v b l
  obtain ⟨u,i,r,h₀,n⟩ := g.resume l a m.positive
  let y : Kin o A c Z E opt δ k K M N rank H h :=
    ⟨_,_,Y,j,i,u,m,r,a,g.nearby v b l,n,h₀,x.size.next (x.reply e)⟩
  exact ⟨q,y,b,rfl,rfl,m,J,x.after e,l,g.step⟩

/-! A period trace starts from the given physical pair and ends at the first driver stop. -/
structure Trip (x y : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ) (B : ℝ) : Prop where
  trace : ∃ a : ℕ → Kin o A c Z E opt δ k K M N rank H h, ∃ i Link counts,
    (driver e).Journey e K M N rank H Link a i ∧
    (driver e).Balance e Link opt.1 opt.2.1 A c (markedCost c Z) Z (E ∩ o.visible)
      Kin.before ((driver e).priceAt d h) counts ∧
    a 0 = x ∧ a i = y ∧ (driver e).bill a k δ M i = B

theorem run (x : Kin o A c Z E opt δ k K M N rank H h) (v : CanRun A E opt δ)
    (e : Stock.Engine F k δ) :
    ∃ y B J, x.Trip y e B ∧ y.Certified e J := by
  let D : Turn.Driver F (Kin o A c Z E opt δ k K M N rank H h) := driver e
  have sz : ∀ y, Motor.Size (D.state y) (D.x y).scale N := by
    intro y
    change Motor.Size y.motor y.turn.scale N
    rw [y.scale]
    exact y.size
  have rd : ∀ y, Turn.Checkpoint e (D.x y) K M N (D.j y) rank H
      (D.fee y) (D.cut y) (D.width y) := by
    intro y
    obtain ⟨_,r⟩ := y.certify v e
    exact r.check
  have tr : ∀ y, D.go e y = true → ∃ q z, D.Transfer e opt.1 opt.2.1 A c
      (markedCost c Z) Z (E ∩ o.visible) Kin.before (fun _ => q) y z := by
    intro y b
    obtain ⟨_,r⟩ := y.certify v e
    exact r.next v b
  obtain ⟨counts,Link,s,b⟩ := Turn.Driver.connected sz rd (fun _ => rfl) tr
  obtain ⟨a,i,f,t⟩ := s.run x
  obtain ⟨J,r⟩ := (a i).certify v e
  exact ⟨a i,D.bill a k δ M i,J,⟨a,i,Link,counts,t,b,f,rfl,rfl⟩,r⟩

/-! The terminal report contains the actual reversal log, addresses, surviving rows and compressed return input. -/
section
variable {B : ℝ}

def entry (x : Kin o A c Z E opt δ k K M N rank H h) := (x.turn.source,x.motor)

def terminal (x : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ) :
    Turn.Driver.Terminal F := (driver e).ending e x

theorem Trip.stopped (r : x.Trip y e B) : (driver e).go e y = false := by
  obtain ⟨a,i,_,_,t,_,_,g,_⟩ := r.trace
  rw [← g]
  exact t.trace.stopped

theorem Certified.archived (g : y.Certified e J) :
    Ledger.Archived o A (markedCost c Z) y.price J
      (y.turnAt.reversal e).book.run (y.count+1) (y.result e)
      (y.turnAt.reversal e).next rank H N opt :=
  g.call.stored

end

/-! Given a restored feasible basis agreeing on the visible window, obtain the exact next numerical state and receipt. -/
abbrev Receipt (x : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ)
    (Y : Snapshot d m h) (q : NR53.Counts) :=
  (driver e).Release e opt.1 opt.2.1 A c (markedCost c Z) Z (E ∩ o.visible)
    x.before Y q x

theorem Certified.release (g : x.Certified e J) (v : CanRun A E opt δ)
    (f : Feasible A (markedCost c Z) x.price R (x.after e))
    (b : R ∩ o.visible = J ∩ o.visible) :
    ∃ Y : Snapshot d m h, ∃ q, Y.chosen = R ∧ Y.live = x.after e ∧ x.Receipt e Y q := by
  obtain ⟨Y,q,l⟩ := g.landing v f b
  exact ⟨Y,q,l.chosen,l.live,Turn.Driver.release_of_landing (D:=driver e)
    (e:=e) (i:=x) x.scale l g.step g.call.live_eq⟩

def exit (x : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ) :=
  (driver e).exitCharge e x

/-! A single program works for the entire dependent family of periods. The mathematical width and final witnesses are not inputs. -/
set_option maxHeartbeats 1800000 in
theorem Trip.program {I : Type*} {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {n' d' m' h' M' N' r' H' : I → ℕ} [∀ i, NeZero (n' i)]
    {o' : ∀ i, Ledger.Atlas F (U i) (n' i) (d' i) (m' i)}
    {A' : ∀ i, Mat F (d' i) (m' i)} {c' : ∀ i, Fin (m' i) → ℤ}
    {Z' E' : ∀ i, Selection (m' i)} {opt' : I → ℕ × ℕ × Bool}
    {x' y' : ∀ i, Kin (o' i) (A' i) (c' i) (Z' i) (E' i) (opt' i)
      δ k K (M' i) (N' i) (r' i) (H' i) (h' i)}
    {B : I → ℝ} (p : 0 < δ) (u : δ ≤ 1/2) (r : ∀ i, (x' i).Trip (y' i) e (B i)) :
    Paced F (fun i => (x' i).entry) (fun i => (y' i).terminal e) B (fun i => logFactor (M' i)) := by
  classical
  choose a l L b q bal first last eq using fun i => (r i).trace
  have v := Turn.Driver.program p u q
  have m := Paced.input (F:=F) (a:=fun i => (x' i).entry) (T:=B) (Q:=fun i => logFactor (M' i))
  refine ((m.congr ?_).seq (v.mono (U:=B) (fun i => (eq i).le))).congr ?_
  · intro i
    rw [first i]
    rfl
  intro i
  rw [last i]
  rfl

/-! The recovered snapshot changes marks only at visible labels and carries identical singleton prices. -/
section

theorem Certified.margins (g : x.Certified e J) :
    x.count + 1 + 1 ≤ 64*opt.1^12 ∧
    5*(x.turnAt.reversal e).next.source.rows ≤ opt.1^12 ∧
    Fintype.card V ≤ opt.1^8 := by
  have a := x.reserve
  have b := x.position.positive
  exact ⟨by omega,g.call.height,x.op.bounds.pins⟩

variable (r : x.Receipt e Y q)
include r

theorem Receipt.prices : Y.dual.price = x.price.price := r.landing.singletons

theorem Receipt.updated :
    Y.marks = Interval.repair Y.chosen Z (E ∩ o.visible) (opt.1^8) := by
  have g := r.landing.outcome.same.2.2
  change Y.marks = Interval.repair Y.chosen x.before.marks (E ∩ o.visible) (opt.1^8) at g
  rw [x.marks] at g
  exact g

theorem Receipt.changes {old newer : Mem Bool} (a : chosen m old = Z)
    (b : chosen m newer = Y.marks) (j : Fin m) (w : old j.val ≠ newer j.val) :
    j ∈ E ∩ o.visible := by
  by_contra! v
  have g : j ∈ chosen m newer ↔ j ∈ chosen m old := by
    rw [a,b,r.updated,Interval.repair]
    split <;> simp [align,v]
  rw [chosen_iff,chosen_iff] at g
  exact w (Bool.eq_iff_iff.mpr g.symm)

end

/-! Read the numerical state and outer return bit from the physical terminal report, using the newly marked costs. -/
section

def stamped (x : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ) (a : Mem ℤ) :=
  Turn.Driver.stamp (x.terminal e) a

theorem stamped_size (x : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ)
    (a : Mem ℤ) : Motor.Size (x.stamped e a).1 opt.1 N :=
  Turn.Driver.stamp_size (D:=driver e) (i:=x) x.size e a

variable (r : x.Receipt e Y q)
include r

theorem Receipt.restart (v : CanRun A E opt δ) (a : Mem ℤ)
    (f : ∀ j : Fin m, a j.val = markedCost c Y.marks j)
    (b : (x.stamped e a).2 = false) :
    x.exit e = 0 ∧ ∃ w, Motor.Position A c opt.1 (x.stamped e a).1 Y w := by
  obtain ⟨_,g⟩ := v.full
  exact r.stays g x.op.bounds.positive a f b

theorem Receipt.outer (v : CanRun A E opt δ) (a : Mem ℤ)
    (b : (x.stamped e a).2 = true) :
    x.exit e = 1 ∧ (x.ticket e).2.2 = false ∧ Y.Ready A c ∧
      Motor.Header (x.stamped e a).1 Y ∧
      (Y.live.card < opt.1^5 ∨ NR53.Forest.separate (x.stamped e a).1.1 = true) := by
  obtain ⟨_,g⟩ := v.full
  exact r.stops g x.op.bounds.positive a b

end

end Kin
end Bound
end

/-! A numerical prefix cannot gain vertices. This yields strict progress after a nonempty exchange. -/
namespace Bound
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

theorem remaining_vertices (v : Prefix A c Y W q) :
    W.vertices ≤ Y.vertices := by
  induction v with
  | start => exact le_rfl
  | @more X Z d e p g ih =>
    refine le_trans ?_ ih
    cases g with
    | move => omega
    | tie => exact le_rfl
    | watch => exact le_rfl
    | shrink => omega

theorem remaining_fewer (v : Prefix A c Y W q) (k : W.live.card < Y.live.card) :
    W.todo < Y.todo :=
  Nat.add_lt_add_of_le_of_lt (remaining_vertices v) k

theorem Course.header_zero (g : Course A c s Y w) (z : s.elapsed = 0) :
    Header s Y := by
  obtain ⟨a,b,p⟩ := g.dimensions
  refine ⟨a,b,p,?_,?_⟩
  · cases g with
    | retry q => exact q.live
    | width _ q => exact q.live
  have e := g.start
  rw [path,z,Nat.zero_add,dualAt,State.current_zero] at e
  exact e

theorem folded_count (v : b.2.1 = true) (p : b.2.2.1 = false) (g : Header (s.next b) W) :
    W.dual.live.card ≤ (path s d h b.1).live.card := by
  let X := {W with dual := path s d h b.1}
  have r : AtArrival s b X := by
    rw [State.finished v p] at g
    exact ⟨g.rows,g.pairs,(s.arrived_count b).symm.trans g.edges,g.live,rfl,v⟩
  obtain ⟨ρ,_,_,k⟩ := r.fold p
  rw [← g.dual,k.dual]
  exact Prices.no_more X.dual ρ

end Motor
end Bound

/-! A completed internal search strictly reduces the numerical rank unless it merely clears an old retry. -/
section
open Finset Wedge Wedge.Spin Spin.Deferred Ordinary Substitute.Pool NR53.Interval
open scoped Classical
namespace Bound
variable {F : Type} [Field F] [DecidableEq F]
  {V : Type} [Fintype V] [DecidableEq V] {n d m h : ℕ} [NeZero n]
  {o : Ledger.Atlas F V n d m} {A : Mat F d m} {c : Fin m → ℤ}
  {Z E J R S : Selection m} {T : Selection d} {opt : ℕ × ℕ × Bool}
  {δ : ℝ} {k K M N rank H : ℕ} {e : Stock.Engine F k δ}
namespace Kin
variable {x y : Kin o A c Z E opt δ k K M N rank H h} {q : NR53.Counts} {Y : Snapshot d m h}

section

structure Step (x y : Kin o A c Z E opt δ k K M N rank H h) (e : Stock.Engine F k δ) : Prop where
  go : (driver e).go e x = true
  next : (driver e).Next e x y
  search : Stock.SearchStep k opt.1 opt.2.1 A (markedCost c Z) x.price Z (E ∩ o.visible)
    x.before.chosen x.before.live y.before.chosen y.before.live x.turnAt.request (x.ticket e)
  history : ∃ q, Snapshot.Prefix A c x.before y.before q

variable (r : x.Step y e)
include r

theorem Step.same : x.motor.next (x.reply e) = y.motor := r.next.state

theorem Step.hit : (x.reply e).2.1 = true := (continuing r.go).2.1

theorem Step.width : (x.reply e).1 = x.width :=
  (Turn.reaches_end r.hit).1

theorem Step.active (s : (x.ticket e).2.2 = false) :
    y.motor.moving = true ∧ y.motor.elapsed = 0 := by
  have f : (x.reply e).2.2.1 = false := s
  rw [← r.same,Motor.State.finished r.hit f]
  exact ⟨rfl,rfl⟩

theorem Step.smaller (s : (x.ticket e).2.2 = false) :
    y.before.vertices ≤ (Motor.path x.motor d h x.width).live.card + 1 := by
  obtain ⟨a,b⟩ := r.active s
  have g := y.position.course.ready y.position.prepared a
  have k := y.position.course.header_zero b
  rw [← r.same] at k
  rw [g.exactCount,← r.width]
  exact Nat.add_le_add_right (Motor.folded_count r.hit s k) _

end

/-! All rank-preserving internal links turn a stopped retry into a positive movement. -/
theorem Step.bound (r : x.Step y e) :
    y.before.todo < x.before.todo ∨ (x.motor.moving = false ∧ y.motor.moving = true) := by
  obtain ⟨q,v⟩ := r.history
  by_cases p : y.before.live.card < x.before.live.card
  · exact Or.inl (Motor.remaining_fewer v p)
  have s : (x.ticket e).2.2 = false := Bool.eq_false_iff.mpr
    (fun b => p (r.search.flags.retry.mp b).1)
  cases b : x.motor.moving with
  | false => exact Or.inr ⟨rfl,(r.active s).1⟩
  | true =>
    refine Or.inl (x.position.course.fewer b x.position.prepared
      r.search.out.sub (r.smaller s) ?_)
    intro _
    rw [x.marks,← r.width]
    exact Stock.Meter.exhausted_on_idle r.search p

theorem Step.shorter (r : x.Step y e) (m : x.motor.moving = true) :
    y.before.todo < x.before.todo :=
  r.bound.resolve_right fun b => Bool.noConfusion (m.symm.trans b.1)

/-! A run starting in motion either consists of one terminal call or loses numerical rank before that terminal call. -/
section
variable {B : ℝ}

theorem Trip.steps (r : x.Trip y e B) :
    ∃ a : ℕ → Kin o A c Z E opt δ k K M N rank H h, ∃ i,
      a 0 = x ∧ a i = y ∧ ∀ t < i, (a t).Step (a (t+1)) e := by
  obtain ⟨a,i,_,counts,t,b,h₀,h₁,_⟩ := r.trace
  refine ⟨a,i,h₀,h₁,?_⟩
  intro l h
  have v := t.link l h
  exact ⟨t.trace.active h,t.step l h,(b.edge _ _ v).call,counts _,b.history _ _ v⟩

theorem Trip.flat (r : x.Trip y e B) (m : x.motor.moving = true)
    (s : x.before.todo ≤ y.before.todo) : y = x := by
  obtain ⟨a,i,f,h₀,t⟩ := r.steps
  rcases Nat.eq_zero_or_pos i with z|v
  · rw [← h₀,z,f]
  have p : (a 0).motor.moving = true := by rw [f]; exact m
  have h : ∀ j, 0 < j → j ≤ i → (a j).before.todo < (a 0).before.todo := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ b
      have g := t j (Nat.lt_of_succ_le b)
      rcases Nat.eq_zero_or_pos j with rfl|e
      · exact g.shorter p
      obtain ⟨_,q⟩ := g.history
      exact lt_of_le_of_lt (Stock.Meter.nonincreasing q) (ih e (Nat.le_of_lt b))
  have k := h i v le_rfl
  rw [f,h₀] at k
  exact (k.not_ge s).elim

/-! Rank preservation from a moving entry forces a truncated movement and rules out any outer exit. -/
theorem Trip.pending (r : x.Trip y e B) (l : y.Receipt e Y q)
    (m : x.motor.moving = true) (w : Y.todo = x.before.todo) :
    y = x ∧ (y.reply e).2.1 = false := by
  have h : Y.todo ≤ y.before.todo := Stock.Meter.nonincreasing l.landing.history
  have g := r.flat m (w ▸ h)
  refine ⟨g,Bool.eq_false_iff.mpr ?_⟩
  intro a
  have u : y.motor.moving = true := by rw [g]; exact m
  have v : Y.todo < y.before.todo :=
    l.landing.trial.decreases l.landing.outcome a u
  rw [g] at v
  exact v.ne w

theorem Trip.unfinished (r : x.Trip y e B) (l : y.Receipt e Y q)
    (a : Mem ℤ) (m : x.motor.moving = true) (w : Y.todo = x.before.todo) :
    (y.stamped e a).2 = false ∧ (y.stamped e a).1.moving = true := by
  obtain ⟨g,b⟩ := r.pending l m w
  change Motor.leave (y.reply e).2.1 (y.motor.permit (y.reply e) y.turn.scale) = false ∧
    (Motor.departure (y.motor.next (y.reply e)) (y.reply e).2.1 a).moving = true
  rw [Motor.leave,Motor.departure,b,ite_eq_right (by decide),Motor.State.suspended b]
  exact ⟨rfl,show y.motor.moving = true by rw [g];exact m⟩

end

end Kin
end Bound
end

end NR53.Branched.Rescan.Period
