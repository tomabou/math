import NR53.InitLabPeriodKinUnfinished
import NR53.InitLabPeriodInitialOpen
import NR53.LapwingDepositArchive
import NR53.LapwingReceiptSpace
import NR53.LapwingCenterOrientation
import NR53.RescanWatch
import NR53.InitLabPeriodMotorHold
import NR53.TieLabMidBalance

/-! The amount spent in a continuing window is charged either to the elapsed area or to the observed prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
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

theorem Journey.window
    (r : D.Journey e K M N rank H Link a n)
    (b : D.Balance e Link u t A base c Z E before (D.priceAt d h) counts)
    (uk : 0 < u) (zero : (D.x (a 0)).kit.tick = 0)
    (z : D.Release e u t A base c Z E (before (a n)) Y last (a n)) :
    Windows u (total counts last a n) 1 (D.exitCharge e (a n)) := by
  have v : Chosen.Ended e (D.x ∘ a) (D.fee ∘ a) (D.width ∘ a)
      u n (D.exitCharge e (a n)) :=
    r.ended z.scale (fun l _ p => z.landing.exit_paid z.scale uk z.live l p)
  apply v.funded (r.clocked b zero z.landing.area) r.trace uk
  rw [expense,ite_eq_right (lt_irrefl _)]
  exact z.landing.credit

end Driver
end Turn
end Bound

/-! The numerical prefix and window inequality use the same aggregate counters of the same execution. -/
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

theorem Trip.account {B : ℝ} (r : x.Trip y e B) (v : CanRun A E opt δ)
    (z : x.turn.kit.tick = 0) (l : y.Receipt e Y q) :
    ∃ total, Stock.Meter.Windows opt.1 total 1 (y.exit e) ∧
      ∀ P₀ R₀, Stock.Meter.Tally A c δ opt.1 M P₀ R₀ x.before Y total (y.exit e)
        (B + P₀ + Stock.surcharge (y.ticket e)*R₀) := by
  obtain ⟨a,i,_,counts,t,m,s,h₀,f⟩ := r.trace
  rw [← s] at z
  rw [← h₀] at l
  rw [← s,← h₀,← f]
  refine ⟨Turn.Driver.total counts q a i,t.window m x.op.bounds.positive z l,?_⟩
  intro P₀ R₀
  exact t.settlement m x.op.bounds.kp x.op.bounds.positive v.medium v.small z l

/-! The actual search bill covers at least one call and its numerical preprocessing, even on an immediate interruption. -/
section
variable {B : ℝ}

theorem Trip.first_cost (r : x.Trip y e B) :
    x.turn.visitCost x.motor.feesAt k δ x.width M (Stock.surcharge (x.ticket e)) ≤ B := by
  obtain ⟨a,i,_,_,t,_,h₀,_,f⟩ := r.trace
  have v := Repetition.initial_le (c:=0)
    (fun j h => (t.trace.ready j h).funds x.op.bounds.de)
  rw [← h₀,← f]
  simp only [Repetition.fee,Nat.cast_zero,zero_add] at v
  exact v

theorem Trip.funds (r : x.Trip y e B) : 1 ≤ B := by
  obtain ⟨a,i,_,_,t,_,h₀,_,_⟩ := r.trace
  have v := (t.trace.ready 0 (Nat.zero_le i)).funds x.op.bounds.de
  simp only [Function.comp_apply,h₀] at v
  exact v.trans r.first_cost

end

end Kin
end Bound
end

/-! All displayed pairs and a negative observation test suffice for the controller at entry. -/
section
open Finset Phys Front Ordinary Packing Phys.Reader Phys.Bands.Level Tables Wedge
open Wedge.Spin Spin.Deferred
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool
open NR53.Branched.Rescan.Period.Bound Restitch
open scoped Classical
namespace Projection
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {k K M N h j : ℕ} {δ : ℝ} {slots : Slim.Start F}
  {A : Mat F a.1.1 a.1.2} {c : Fin a.1.2 → ℤ}
  {Y : Snapshot a.1.1 a.1.2 h} {s : Motor.State}

theorem controlled_empty {d m : ℕ} (B : Mat F d m) : Controlled B ∅ := by
  intro J S R T _ _ _
  simp [Interval.mismatch, NR53.distance]

theorem can_run (full : ∃ J, Completed A J ∅) (all : Rescan.visible a = univ)
    (d : a.2.1.1^5 ≤ a.2.1.2) (cap : a.2.1.2 ≤ a.2.1.1^8)
    (sub : SubtreeEstimate δ) : Kin.CanRun A (Rescan.visible a) (params a) δ := by
  refine ⟨full,⟨∅,controlled_empty A,?_⟩,d,cap,sub⟩
  intro i
  exact Or.inl (all.symm ▸ mem_univ i)

theorem screened_gap (d : a.2.1.1^5 ≤ a.2.1.2)
    (f : observeNow (screened a z) z = false) :
    Interval.mismatch (selected a z) (Rescan.marked a) (Rescan.visible (screened a z)) <
      a.2.1.1^8 := by
  by_contra! g
  have yes : observeNow (screened a z) z = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true d,decide_eq_true g⟩
  exact Bool.false_ne_true (f.symm.trans yes)

/-! Start the charged iteration with the archived state and the caller's actual numerical position. -/
set_option maxHeartbeats 1200000 in
theorem begin_kin [NeZero (width z)]
    (q : Current a A (markedCost c Y.marks) Y.dual z) (y : Room a z N)
    (u : Supports z N) (br : Bound.Broad (width z) (cabinet z))
    (ink : Restart.Oriented (selected a z) z.2.1.2.2 z.2.1.2.1)
    (sh : Renew.Feed.Shelf z.2 a.2.1.1 N slots)
    (sp : 200*N ≤ M) (fee : 2*Recovery.constantFor δ ≤ K)
    (large : 12*k ≤ K) (kp : 32 ≤ k) (de : 0 < δ)
    (d : a.2.1.1^5 ≤ a.2.1.2) (f : observeNow (screened a z) z = false)
    (w : Motor.Position A c a.2.1.1 s Y j) (sz : Motor.Size s a.2.1.1 N)
    (sel : selected a z = Y.chosen) (liv : live a z = Y.live)
    (m : Rescan.marked a = Y.marks) :
    ∃ o : Ledger.Atlas F (Pivots a z) (width z) a.1.1 a.1.2,
    ∃ x : Kin o A c (Rescan.marked a) (Rescan.visible a) (params a) δ k K M N
        (a.2.1.1^12) (smallLimit a) h,
      Ledger.Backing o (cabinet z) z.2.1.2.1.1 z.2.1.2.2 z.2.2 (height z)
        (a.2.1.1^2) (a.2.1.1^4) a.2.1.1 N ∧
      o.costs = leafPrice (width z) (cabinet z) ∧
      Kit.Ready x.turn.kit (a.2.1.1^2) N ∧
      x.turn = launchTurn a z slots (projected a z) ∧ x.motor = s ∧ x.before = Y ∧
      x.turn.kit.tick = 0 ∧ Rescan.visible (screened a z) = Rescan.visible a ∩ o.visible ∧
      x.width = j ∧ x.count = firstCount a z ∧ x.answer = z.1 ∧
      (∀ i, (o.base.axis i).val = (Tables.leaves (entryTables a z)).2 i.val) := by
  have hi : (live a z).Nonempty := by rw [liv]; exact card_pos.mp w.positive
  obtain ⟨o,b,costs,ax,r,op⟩ := (open_call q y u ink hi sh sp fee large kp de).deposit q y u hi br
  have screen : Rescan.visible (screened a z) = Rescan.visible a ∩ o.visible := op.screen
  have gap := screened_gap d f
  rw [screen,sel] at gap
  have res : firstCount a z + Y.live.card + 1 ≤ 64*a.2.1.1^12 := by
    have h₀ : 0 < a.2.1.1 := op.bounds.positive
    have p : Fintype.card (Pivots a z) ≤ a.2.1.1^8 := op.bounds.pins
    have l := Nat.pow_le_pow_right h₀ (by decide : 8 ≤ 12)
    have a₀ := q.rows
    have b₀ := w.small
    unfold firstCount
    omega
  rw [sel,← m] at op
  let x : Kin o A c (Rescan.marked a) (Rescan.visible a) (params a) δ k K M N
      (a.2.1.1^12) (smallLimit a) h :=
    ⟨launchTurn a z slots (projected a z),s,Y,j,firstCount a z,z.1,w,liv,m.symm,gap,op,res,sz⟩
  exact ⟨o,x,b,costs,r,rfl,rfl,rfl,rfl,screen,rfl,rfl,rfl,ax⟩

end Projection
end

/-! The computed visible correction equals the mark in the final numerical snapshot. -/
section
open Finset Wedge Wedge.Spin Spin.Deferred Ordinary Substitute.Pool NR53.Interval
open Renew Ledger.Restore Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
open scoped Classical
namespace Bound
namespace Kin
variable {F : Type} [Field F] [DecidableEq F]
  {V : Type} [Fintype V] [DecidableEq V] {n h : ℕ} [NeZero n]
  {a : Settings} {z : State F}
  {o : Ledger.Atlas F V n a.1.1 a.1.2} {A : Mat F a.1.1 a.1.2} {c : Fin a.1.2 → ℤ}
  {J R : Selection a.1.2} {l : Answer} {B : Ledger.Restore.Input F}
  {δ : ℝ} {k K M N rank H : ℕ} {e : Stock.Engine F k δ}
  {x : Kin o A c (Rescan.marked a) (Rescan.visible a) (Projection.params a)
    δ k K M N rank H h}
  {q : NR53.Counts} {Y : Snapshot a.1.1 a.1.2 h}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}

theorem Receipt.fresh_mask (r : x.Receipt e Y q)
    (d : a.2.1.1^5 ≤ a.2.1.2)
    (v : Rescan.visible (screened a z) = Rescan.visible a ∩ o.visible)
    (sel : selected a (released a.1.2 l B) = Y.chosen) :
    chosen a.1.2 (fresh (screened a z) (released a.1.2 l B)) = Y.marks := by
  have g : (screened a z).2.1.1^5 ≤ (screened a z).2.1.2 := d
  rw [r.updated]
  have h₀ := fresh_correct (a:=screened a z) (s:=released a.1.2 l B)
  rw [ite_eq_left g,v] at h₀
  rw [← sel]
  exact h₀

/-! Singleton prices suffice to transport the physical table to the normalized dual tree. -/
structure Matches (a : Settings) (A : Mat F a.1.1 a.1.2)
    (c : Fin a.1.2 → ℤ) (Y : Snapshot a.1.1 a.1.2 h) (N : ℕ) (s : State F) : Prop where
  selected : Rescan.selected a s = Y.chosen
  active : Rescan.live a s = Y.live
  marks : Rescan.marked a = Y.marks
  now : Current a A (markedCost c Y.marks) Y.dual s
  room : Rescan.Room a s N
  light : Rescan.Light s N
  depth : Feed.DepthFit s N
  labels : Restart.Oriented Y.chosen s.2.1.2.2 s.2.1.2.1

theorem Receipt.matches_file {s : State F} {m : Mem Bool} (r : x.Receipt e Y q)
    (sel : selected a s = Y.chosen) (liv : live a s = Y.live) (mm : chosen a.1.2 m = Y.marks)
    (labels : Restart.Oriented Y.chosen s.2.1.2.2 s.2.1.2.1)
    (now : Current (Center.adjust a m) A (markedCost c (chosen a.1.2 m)) x.price s)
    (room : Rescan.Room (Center.adjust a m) s N) (light : Light s N) (depth : Feed.DepthFit s N) :
    Matches (Center.adjust a m) A c Y N s := by
  rw [mm] at now
  refine ⟨sel,liv,mm,⟨?_,now.full.same r.prices,now.ordered,now.sums,now.rows,now.entry⟩,
    room,light,depth,labels⟩
  change Feasible A (markedCost c Y.marks) Y.dual (selected a s) (live a s)
  rw [sel,liv]
  exact r.landing.prepared.valid

/-! The completed full solution and positive live set force a real pair in every returned surface. -/
theorem returned_width (v : CanRun A (Rescan.visible a) (Projection.params a) δ)
    (x : Kin o A c (Rescan.marked a) (Rescan.visible a) (Projection.params a)
      δ k K M N rank H h)
    (g : Granted A (markedCost c (Rescan.marked a)) x.price R o.visible (x.after e)
      l B (4*a.2.1.1^4+2) (8*a.2.1.1^2)) :
    NeZero (Rescan.width (released a.1.2 l B)) := by
  obtain ⟨P,fp⟩ := v.full
  have pos : 0 < a.1.1 :=
    x.position.positive.trans_le (card_le_univ _ |>.trans_eq (Fintype.card_fin _))
  have p : 0 < P.card := by
    have b := fp.2
    rw [card_empty] at b
    omega
  obtain ⟨i,_⟩ := card_pos.mp p
  obtain ⟨n,τ,α,q,P₀,A₀,H₀,f,_,_⟩ := g.finalFile
  have a₀ := ((Branched.layout τ).leg (i,false)).isLt
  have b₀ : Rescan.width (released a.1.2 l B) = n := f.board.size
  exact ⟨ne_of_gt ((Nat.zero_lt_of_lt a₀).trans_eq b₀.symm)⟩

/-! Every changed mark has a visible witness in the restored file and the same size bounds apply. -/
theorem Receipt.enter (r : x.Receipt e Y q) (sel : Y.chosen = R) (ac : Y.live = x.after e)
    (v : CanRun A (Rescan.visible a) (Projection.params a) δ)
    (f : Feasible A (markedCost c (Rescan.marked a)) x.price R (x.after e))
    (g : Granted A (markedCost c (Rescan.marked a)) x.price R o.visible (x.after e)
      l B (4*a.2.1.1^4+2) (8*a.2.1.1^2))
    (screen : Rescan.visible (screened a z) = Rescan.visible a ∩ o.visible)
    (slack : 28*a.1.1+5 ≤ a.2.1.1^12) (span : 13*(B.2.2.1.width+1) ≤ N)
    (all : 100*(a.1.1+a.1.2+1) ≤ N) (log : B.2.2.1.count ≤ 152*N*logFactor N) :
    let u := released a.1.2 l B
    Center.Enter a u (fresh (screened a z) u) N A c x.price := by
  let u := released a.1.2 l B
  have small : (x.after e).card ≤ a.2.1.2 := by
    have t := x.op.cap
    rw [x.rows] at t
    rw [← ac]
    have b : Y.live ⊆ x.before.live := r.landing.trial.sub
    exact (card_le_card b).trans t
  have room : Rescan.Room a u N := g.space f slack x.op.bounds.cap span all
  obtain ⟨light,depth⟩ := g.bounded f small room log
  have gap := r.fresh_mask v.medium screen (l:=l) (B:=B) (g.masks.1.trans sel.symm)
  refine ⟨g.current f small room.row,room,light,depth,returned_width v x g,?_,?_⟩
  · exact Rescan.adjusted (a:=screened a z) (s:=u)
  exact g.aware (U:=live a u) (fun i h => (mem_inter.mp (r.changes rfl gap i h)).2)

/-! Use the restored table directly or run one observation according to the recorded visibility test. -/
def presented (solver : Sparse.Input F → Sparse.Stage F) (a : Settings) (z u : State F) :=
  if observeNow (screened a z) u then Center.updated solver a u (fresh (screened a z) u)
  else u

theorem Receipt.reissued {u : State F} (r : x.Receipt e Y q)
    (sel : selected a u = Y.chosen) (ac : live a u = Y.live)
    (labels : Restart.Oriented Y.chosen u.2.1.2.2 u.2.1.2.1)
    (m : chosen a.1.2 (fresh (screened a z) u) = Y.marks)
    (q₀ : Center.Enter a u (fresh (screened a z) u) N A c x.price)
    (issuer : Issuer F) (solves : Repair.Actual.Forest.Solves solver) :
    Matches (Center.adjust a (fresh (screened a z) u)) A c Y N (presented solver a z u) := by
  unfold presented
  split
  · obtain ⟨now,room,light,depth⟩ := q₀.balanced issuer solves
    refine r.matches_file (s:=Center.updated solver a u (fresh (screened a z) u)) sel ac m ?_ now room light depth
    rw [← sel] at labels ⊢
    exact q₀.labels_updated labels solver
  next h =>
    have eq : fresh (screened a z) u = a.2.2.1 := ite_eq_right h
    rw [eq] at m ⊢
    exact r.matches_file sel ac m labels q₀.toCurrent q₀.room q₀.light q₀.depth

/-! The actual restored mask triggers exactly the same observation as the certified answer. -/
theorem Certified.observed {u : State F} (g : x.Certified e J)
    (v : CanRun A (Rescan.visible a) (Projection.params a) δ)
    (screen : Rescan.visible (screened a z) = Rescan.visible a ∩ o.visible)
    (eq : selected a u ∩ o.visible = J ∩ o.visible) :
    observeNow (screened a z) u = (x.ticket e).2.1 := by
  have exposed : selected a u ∩ (Rescan.visible a ∩ o.visible) =
      J ∩ (Rescan.visible a ∩ o.visible) := by
    rw [inter_left_comm,eq,inter_left_comm]
  have count : errorCount (screened a z) u =
      mismatch J (Rescan.marked a) (Rescan.visible a ∩ o.visible) := by
    change mismatch (selected a u) (Rescan.marked a) (Rescan.visible (screened a z)) = _
    rw [screen,mismatch,exposed]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [observeNow,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,count]
  constructor
  · intro b
    by_contra! f
    exact (not_lt.mpr b.2) (Motor.quiet g.step (Bool.eq_false_iff.mpr f) v.medium x.near)
  intro w
  exact ⟨v.medium,(g.step.flags.watch.mp w).2.2.2⟩

/-! The restoration and observation branches both realize the snapshot of the charged period. -/
theorem Certified.redeem (cert : x.Certified e J)
    (v : CanRun A (Rescan.visible a) (Projection.params a) δ)
    (f : Feasible A (markedCost c (Rescan.marked a)) x.price R (x.after e))
    (b : R ∩ o.visible = J ∩ o.visible)
    (g : Granted A (markedCost c (Rescan.marked a)) x.price R o.visible (x.after e)
      l B (4*a.2.1.1^4+2) (8*a.2.1.1^2))
    (screen : Rescan.visible (screened a z) = Rescan.visible a ∩ o.visible)
    (slack : 28*a.1.1+5 ≤ a.2.1.1^12) (span : 13*(B.2.2.1.width+1) ≤ N)
    (all : 100*(a.1.1+a.1.2+1) ≤ N) (log : B.2.2.1.count ≤ 152*N*logFactor N)
    (issuer : Issuer F) (solves : Repair.Actual.Forest.Solves solver) :
    let u := released a.1.2 l B
    let m := fresh (screened a z) u
    ∃ Y : Snapshot a.1.1 a.1.2 h, ∃ q, Y.chosen = R ∧ Y.live = x.after e ∧ x.Receipt e Y q ∧
      Center.Enter a u m N A c x.price ∧
      observeNow (screened a z) u = (x.ticket e).2.1 ∧
      Matches (Center.adjust a m) A c Y N (presented solver a z u) := by
  let u := released a.1.2 l B
  obtain ⟨Y,q,sel,ac,r⟩ := cert.release v f b
  have live₀ : live a u = Y.live := g.masks.2.trans ac.symm
  have sel₀ : selected a u = Y.chosen := g.masks.1.trans sel.symm
  have labels : Restart.Oriented Y.chosen u.2.1.2.2 u.2.1.2.1 := by
    rw [sel]
    exact g.labels
  have mm := r.fresh_mask (l:=l) (B:=B) v.medium screen sel₀
  have m := r.enter sel ac v f g screen slack span all log
  refine ⟨Y,q,sel,ac,r,m,cert.observed (u:=u) v screen ?_,?_⟩
  · rw [sel₀,sel,b]
  exact r.reissued sel₀ live₀ labels mm m issuer solves

end Kin
end Bound
end

end NR53.Branched.Rescan.Period
