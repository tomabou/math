import NR53.LapwingDeskMask
import NR53.LapwingCenterOrientation
import NR53.LapwingCenterScale
import NR53.InitLabPeriodMotorReplace
import NR53.InitLabPeriodMotorObserve
import NR53.TieLabMeterRestart
import NR53.InitLabPeriodKinAccept

/-! Read and prepare one desk before testing whether to start a priced period or renew the marks. -/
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
variable {H : ℕ}
  {s t : Frame i} {j : ℕ}
open Wedge.Spin.Deferred.Ledger Hidden
variable {E : ℕ}
variable {Z W : Type} {v : I → Visit F} {src : I → Z} {middle : I → W}
open Restitch Phys Phys.Bands.Level
variable {a : I → Settings} {z : I → State F} {slots : I → Slim.Start F}
  {size : I → ℕ}

theorem input_pc (p : 0 < δ) (v : I → Visit F) :
    Paced F (fun i => (v i).2.val.read) (fun i => (v i).2.val.desk)
      (fun i => due δ (v i)) (fun i => delay (v i)) := by
  let x i := (v i).2.val
  let a i := (x i).setting
  let n i := (v i).1.N
  let t i := due δ (v i)
  let s i := delay (v i)
  have c (i) := (v i).2.property.toCoherent
  have b i := Broad.backing p (c i).now (c i).room (c i).light (c i).depth
  have k := Broad.program p a (fun i => (x i).data) n b
  have f := Paced.input (F:=F) (a:=fun i => (x i).read) (T:=t) (Q:=s)
  have w : Paced F (fun i => (x i).read) (fun i => (x i).book) t s :=
    f.fst.seq ((k.mono (fun i => clean_price δ (a i) (n i))).cap
      (fun i => logFactor_mono (Nat.le_mul_of_pos_left _ (by decide : 0 < 200))))
  have r := pay_mask p (fun i => (c i).clean_space) (fun i => (x i).sheet)
  exact (w.pair (w.thenPaid r)).pair f.snd

theorem due_budget (p : 0 < δ) (v : I → Visit F) : Budget (fun i => due δ (v i)) :=
  fun i => (allocations p (v i).1).1

theorem test_pc (p : 0 < δ) (v : I → Visit F) :
    Paced F (fun i => (v i).2.val.desk) (fun i => (v i).2.val.probe)
      (fun i => due δ (v i)) (fun i => delay (v i)) := by
  have h := Paced.input (F:=F) (a:=fun i => (v i).2.val.desk)
    (T:=fun i => due δ (v i)) (Q:=fun i => delay (v i))
  exact (h.fst.snd.pair h.fst.fst.fst.snd).thenPaid
    (paid_watch (a:=fun i => (v i).2.val.masked) (due_budget p v)
      (fun i => (allocations p (v i).1).2.2.2.2) (fun i => (v i).2.val.clean)).1

def Premise (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (E : ℕ) (l : Bool) : Prop :=
  ∀ {J : Type} (v : J → Visit F), (∀ i, (v i).2.val.probe = l) →
    Serve δ E v (fun j => (v j).2.val.desk)

theorem with_periods (p : 0 < δ) (s : Premise F δ E true) (c : Premise F δ E false) :
    Nonempty (Solver F δ) := by
  apply Serve.wrap (E:=E) p
  apply Serve.before _ (input_pc p (fun i : Visit F => i))
  apply Serve.split (test_pc p (fun i : Visit F => i))
  · exact s _ (fun i => i.property)
  exact c _ (fun i => Bool.eq_false_iff.mpr i.property)

/-! Reading the visible mask at the beginning of a period gives exactly the prescribed observation. -/
section
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track Recovery.Extract
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}

def Frame.seen (s : Frame i) :=
  Restarting.seen s.snap (Rescan.visible s.masked) (i.u^8)

def Frame.updated (s : Frame i) (solver : Sparse.Input F → Sparse.Stage F) :=
  Center.updated solver s.masked s.clean s.paint

def Frame.readjust (s : Frame i) (solver : Sparse.Input F → Sparse.Stage F) : Frame i :=
  let z := s.updated solver
  let a := recoverFees i.x.1.pairs (Feed.thin z)
  ⟨z,s.motor.reconsider a,s.paint,s.seen⟩

theorem Call.window_large (i : Call F) : i.u^5 ≤ i.u^8 :=
  Nat.pow_le_pow_right i.mid.scope.positive (by decide)

theorem Coherent.observed (q : Coherent s) (l : s.probe = true) :
    i.u^8 ≤ mismatch s.snap.chosen s.snap.marks (Rescan.visible s.masked) := by
  have m := of_decide_eq_true (Bool.and_eq_true_iff.mp l).2
  rw [← q.selected,← q.marks]
  exact m

theorem Coherent.painted (q : Coherent s) :
    chosen i.x.1.pairs s.paint = s.seen.marks := by
  have m : s.masked.2.1.1^5 ≤ s.masked.2.1.2 := Call.window_large i
  have h := fresh_correct (a:=s.masked) (s:=s.clean)
  rw [ite_eq_left m] at h
  unfold Frame.seen Restarting.seen
  rw [← q.selected,← q.marks]
  exact h

theorem Coherent.changed_labels (q : Coherent s) (l : s.probe = true)
    (solver : Sparse.Input F → Sparse.Stage F) :
    Restart.Oriented s.snap.chosen (s.updated solver).2.1.2.2 (s.updated solver).2.1.2.1 := by
  rw [← q.selected]
  exact (q.intake l).labels_updated q.clean_ink solver

/-! The watch branch has one completed opening, one paid observation and no middle-band exit. -/
theorem Coherent.funded (q : Coherent s) (l : s.probe = true)
    (issuer : Issuer F) (v : Forest.Solves solver) :
    Coherent (s.readjust solver) := by
  obtain ⟨b,r,u,t⟩ := (q.intake l).balanced issuer v
  have g : chosen s.masked.1.2 s.paint = s.seen.marks := q.painted
  rw [g] at b
  exact ⟨q.selected,q.active,q.painted,
    ⟨b.valid,b.full,b.ordered,b.sums,b.rows,b.entry⟩,
    ⟨r.row,r.scale,r.span,r.page,r.main⟩,u,t,q.changed_labels l solver,q.size.reconsider _⟩

theorem Active.again (q : Active s) (l : s.probe = true)
    (issuer : Issuer F) (v : Forest.Solves solver) : Active (s.readjust solver) := by
  obtain ⟨_,p⟩ := q.position
  obtain ⟨_,f⟩ := i.mid.scope.starts.full
  have h := q.funded l issuer v
  exact ⟨h,p.seen f _ (recovered_fee h.now)⟩

theorem mask_expense {p n : ℕ} {A B D : Selection p} (a : n ≤ mismatch A B D) :
    n ≤ Interval.marks B (Interval.repair A B D n) := by
  rw [Interval.pay,exceed,ite_eq_left a]
  exact a

theorem Coherent.changed (q : Coherent s) (l : s.probe = true) :
    Windows i.u (Restarting.count s.snap (Rescan.visible s.masked) (i.u^8)) 1 0 := by
  apply Windows.observed i.mid.scope.positive
  change i.u^8 ≤ Interval.marks s.snap.marks
    (Interval.repair s.snap.chosen s.snap.marks (Rescan.visible s.masked) (i.u^8))
  exact mask_expense (q.observed l)

theorem Active.reopen (q : Active s) (l : s.probe = true)
    (issuer : Issuer F) (v : Forest.Solves solver)
    (w : 1 ≤ P) (f : (↑(limit i.u+i.N:ℕ):ℝ) ≤ P) (k : 0 ≤ R) :
    Passage δ M P R s (s.readjust solver) false (P+R) := by
  obtain ⟨_,g⟩ := q.position
  exact ⟨fun _ => q.again l issuer v,fun e => Bool.noConfusion e,fun m _ => ⟨rfl,m⟩,
    ⟨_,q.changed l,Tally.observed g.prepared.valid i.mid.scope.positive (q.observed l)⟩,
    w.trans (le_add_of_nonneg_right k),f.trans (le_add_of_nonneg_right k)⟩

/-! Call the paid repricing routine with the mask read by the same decision program. -/
structure Reader (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (E : ℕ) where
  issuer : Issuer F
  solver : Sparse.Input F → Sparse.Stage F
  service : Wide.Service issuer δ (Wide.price δ E) logFactor
  pos : 0 < δ
  small : δ ≤ 1/2
  solves : Forest.Solves solver

theorem fixed_adjust : Fixed F (fun y : Settings × Mem Bool => Center.adjust y.1 y.2) := by
  have t := Fixed.var (F:=F) (X:=Settings × Mem Bool)
  exact t.fst.fst.pair (t.fst.snd.fst.pair (t.snd.pair t.fst.snd.snd.snd))

theorem admissible (q : Coherent s) (l : s.probe = true) :
    Center.admissible (s.masked,s.clean) s.paint (200*i.N) :=
  ⟨i.N,Nat.le_mul_of_pos_left _ (by decide),i.x.2.1,i.x.1.matrix,i.c,s.snap.dual,q.intake l⟩

theorem roomy (i : Call F) : 165 ≤ 200*i.N := by
  have h := i.mid.scope.count
  omega

def fullBill (δ : ℝ) (E : ℕ) (a : Visit F) := due δ a + repairFee E a.1.u a.1.N

theorem approve (δ : ℝ) (E : ℕ) (a : Visit F) : due δ a ≤ fullBill δ E a :=
  le_add_of_nonneg_right (repair_pos ..)

theorem full_budget (h : 0 < δ) (E : ℕ) (v : I → Visit F) :
    Budget (fun i => fullBill δ E (v i)) :=
  fun i => (due_budget h v i).trans (approve ..)

theorem update_pc (r : Reader F δ E) (v : I → Visit F)
    (w : ∀ i, (v i).2.val.probe = true) :
    Paced F (fun i => (v i).2.val.desk)
      (fun i => ((v i).2.val.paint, Feed.thin ((v i).2.val.updated r.solver)))
      (fun i => fullBill δ E (v i)) (fun i => delay (v i)) := by
  let y i := (v i).2.val
  let b i := fullBill δ E (v i)
  let t i := delay (v i)
  have u := Paced.input (F:=F) (a:=fun i => (y i).desk) (T:=b) (Q:=t)
  have a := u.fst.snd.pair u.fst.fst.fst.snd
  have m := a.thenPaid (paid_watch (a:=fun i => (y i).masked) (full_budget r.pos E v)
    (fun i => (allocations r.pos (v i).1).2.2.2.2.trans (approve ..)) (fun i => (y i).clean)).2
  have c := Center.uniform (M₀:=fun i => 200*(v i).1.N)
    (x:=fun i => ((y i).masked,(y i).clean)) (ℓ:=fun i => (y i).paint)
    r.service r.pos r.small r.solves (fun i => roomy (v i).1)
    (fun i => admissible (v i).2.property.toCoherent (w i))
  exact m.pair ((a.pair m).seq (c.mono (fun i =>
    le_add_of_nonneg_left (fee_pos δ (v i).1.u (v i).1.N)))).fst

/-! Return the actual surface, fee array and suspended tree in the nonterminal observation branch. -/
theorem full_pc (r : Reader F δ E) (v : I → Visit F)
    (w : ∀ i, (v i).2.val.probe = true) :
    Paced F (fun i => (v i).2.val.desk)
      (fun i => ((v i).2.val.readjust r.solver).read)
      (fun i => fullBill δ E (v i)) (fun i => delay (v i)) := by
  let y i := (v i).2.val
  let b i := fullBill δ E (v i)
  let t i := delay (v i)
  let z i := Feed.thin ((y i).updated r.solver)
  let p i := (v i).1.x.1.pairs
  have u := Paced.input (F:=F) (a:=fun i => (y i).desk) (T:=b) (Q:=t)
  have a := u.fst.fst.fst.fst
  have c := update_pc r v w
  have h := full_budget r.pos E v
  have m := (a.fst.snd.pair c.snd).thenPaid (paid_fees p z h
    (fun i => (allocations r.pos (v i).1).2.2.2.2.trans (approve ..)))
  have l := Motor.paid_reprice (F:=F) (r:=fun i => (y i).motor) (a:=fun i => recoverFees (p i) (z i))
    (fun i => (v i).2.property.size)
  have f := (u.snd.pair m).thenPaid (l.mono
    (fun i => (allocations r.pos (v i).1).2.2.1.trans (approve ..)))
  exact (((a.pair c.fst).thenFixed fixed_adjust h).pair c.snd).pair f

theorem watch_service (r : Reader F δ E) : Premise F δ E true := by
  intro I v w
  let x := fun i => (v i).2.val
  let y := fun i => (x i).readjust r.solver
  let b := fun i => fullBill δ E (v i)
  refine ⟨fun i => (y i,false,b i),?_,?_⟩
  · intro i
    have h := allocations r.pos (v i).1
    exact ⟨approve ..,(v i).2.property.reopen (w i) r.issuer r.solves h.1 h.2.1 (repair_pos ..)⟩
  have p := full_pc r v w
  exact (p.thenFixed (.bit true) (full_budget r.pos E v)).pair (p.pair p)

/-! The terminal payload grants the surcharge only when the visible mismatch test succeeds. -/
section
variable {r : Reader F δ E} {payload : I → State F} {term : I → Turn.Driver.Terminal F}
  {bill : I → ℝ}

def shownMask (s : Frame i) (u : State F) := fresh s.masked u
def hasChange (s : Frame i) (u : State F) := observeNow s.masked u
def newData (r : Reader F δ E) (s : Frame i) (u : State F) :=
  Kin.presented r.solver s.setting s.clean u

structure Redeem (r : Reader F δ E) (v : I → Visit F) (payload : I → State F)
    (bill : I → ℝ) : Prop where
  base : ∀ i, due δ (v i) ≤ bill i
  add : ∀ i, hasChange (v i).2.val (payload i) = true →
    repairFee E (v i).1.u (v i).1.N ≤ bill i
  admit_data : ∀ i, Center.admissible ((v i).2.val.setting,payload i)
    (shownMask (v i).2.val (payload i)) (200*(v i).1.N)

theorem Redeem.budget (h : Redeem r v payload bill) : Budget bill :=
  fun i => (due_budget r.pos v i).trans (h.base i)

theorem Redeem.pairs (h : Redeem r v payload bill) (i) :
    ((v i).1.x.1.pairs:ℝ) ≤ bill i :=
  (allocations r.pos (v i).1).2.2.2.2.trans (h.base i)

def returnsFrom (v : I → Visit F) (i : I) := (v i).2.val.desk

def route (v : I → Visit F) (i : I) := delay (v i)

theorem Redeem.paint (h : Redeem r v payload bill)
    (g : Paced F (returnsFrom v) (fun i => Feed.thin (payload i)) bill (route v)) :
    Paced F (returnsFrom v) (fun i => hasChange (v i).2.val (payload i)) bill (route v) ∧
    Paced F (returnsFrom v) (fun i => shownMask (v i).2.val (payload i)) bill (route v) := by
  have u := Paced.input (F:=F) (a:=returnsFrom v) (T:=bill) (Q:=route v)
  have a := u.fst.snd.pair g
  have b := paid_watch (a:=fun i => (v i).2.val.masked) h.budget h.pairs payload
  exact ⟨a.thenPaid b.1,a.thenPaid b.2⟩

/-! Branch after restoration and keep the old surface when no observations are issued. -/
theorem Redeem.program (h : Redeem r v payload bill)
    (g : Paced F (returnsFrom v) (fun i => Feed.thin (payload i)) bill (route v)) :
    Paced F (returnsFrom v)
      (fun i => Feed.thin (newData r (v i).2.val (payload i))) bill (route v) := by
  let l i := hasChange (v i).2.val (payload i)
  obtain ⟨a,b⟩ := h.paint g
  have u := Paced.input (F:=F) (a:=returnsFrom v) (T:=bill) (Q:=route v)
  apply Paced.split (t:=l) h.budget a
  · let J := {i // l i = true}
    let f (j : J) := j.val
    have d := (u.fst.fst.fst.fst.pair g).pair b
    have q := Center.uniform (x:=fun j : J => ((v (f j)).2.val.setting,payload (f j)))
      (ℓ:=fun j => shownMask (v (f j)).2.val (payload (f j)))
      (M₀:=fun j => 200*(v (f j)).1.N)
      r.service r.pos r.small r.solves (fun j => roomy (v (f j)).1)
      (fun j => h.admit_data (f j))
    refine ((d.pull f).seq (q.mono (fun j => h.add (f j) j.property))).fst.congr ?_
    intro j
    have e : observeNow (screened (v j).2.val.setting (v j).2.val.clean) (payload j) = true :=
      j.property
    unfold newData Kin.presented
    rw [ite_eq_left e]
    rfl
  refine (g.pull (fun j : {i // l i ≠ true} => j.val)).congr ?_
  intro j
  have e : observeNow (screened (v j).2.val.setting (v j).2.val.clean) (payload j) ≠ true :=
    j.property
  unfold newData Kin.presented
  rw [ite_eq_right e]

/-! The exposed output contains only fresh data and the stop flag calculated from the terminal report. -/
def releasedReply (r : Reader F δ E) (s : Frame i) (d : Turn.Driver.Terminal F)
    (u : State F) (Y : Snap i) (C : ℝ) : Reply i :=
  let a := newData r s u
  (Handback.next i d (shownMask s u) a Y,Handback.stop i d a,C)

theorem Redeem.returned_pc (h : Redeem r v payload bill)
    (g : Paced F (returnsFrom v) (fun i => Feed.thin (payload i)) bill (route v))
    (d : Paced F (returnsFrom v) term bill (route v)) (Y : ∀ i, Snap (v i).1) :
    Paced F (returnsFrom v)
      (fun i => returned (releasedReply r (v i).2.val (term i) (payload i) (Y i) (bill i)))
      bill (route v) := by
  have u := Paced.input (F:=F) (a:=returnsFrom v) (T:=bill) (Q:=route v)
  let x i := newData r (v i).2.val (payload i)
  have f := h.program g
  have m := (h.paint g).2
  have a := u.fst.fst.fst.fst
  have j := (a.fst.snd.pair f).thenPaid (paid_fees
    (fun i => (v i).1.x.1.pairs) (fun i => Feed.thin (x i)) h.budget h.pairs)
  have z := (d.pair j).thenFixed Turn.Driver.fixed_stamp h.budget
  have t := (((a.pair m).thenFixed fixed_adjust h.budget).pair f).pair z.fst
  exact (z.snd.thenFixed Fixed.var.neg h.budget).pair (t.pair t)

theorem Redeem.serve (h : Redeem r v payload bill)
    (g : Paced F (returnsFrom v) (fun i => Feed.thin (payload i)) bill (route v))
    (d : Paced F (returnsFrom v) term bill (route v))
    (ok : ∀ i, ∃ Y : Snap (v i).1,
      Correct δ E (v i) (releasedReply r (v i).2.val (term i) (payload i) Y (bill i))) :
    Serve δ E v (returnsFrom v) := by
  choose Y a using ok
  exact ⟨_,a,h.returned_pc g d Y⟩

end

end

end NR53.Branched.Rescan.Outer.MiddleRun
