import NR53.WhinchatNotice

/-! The current matrix, the boundary matrix and the announced time are all taken from the same completed stop. The argument has no history or full price vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Front.Archive.Wide Alarm Skew Skew.Hubs Wedge Phys.Bands
open Reserve Reserve.Strand OrderTree Front.Pulse.Journal
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : Track F} {j n m i k s l t d K C N : ℕ} {J : Issuer F}
  {g : Device F} {π : Alarm.Relay.Scan F} {R : Mem Alarm.Relay.State} {δ : ℝ}
  {p : StartCode F} {b : Forward F} {c : BoardCode F}
  {x old : Cabinet F} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {L : Hubs D H} {P : H → FamilyOut F (Fin n)} {w : Look L x P}
  {ρ : Fin n → ℕ} {S : Finset ℕ} {base : Mem ℕ} {v : Continuation F}
  {e : Ids} {u : Reserve.Strand.Shears F} {q : Initial.Ledger F}
  {r : Mem F} {h : Mem (Pile F)} {A : PriceIndex}
variable {z : Process F} {o : Recorder F} {f : Rates.Program F} {i₀ : Visit z j}

def transfer (l : Projector F) (a : After F) : ActIn F :=
  let p := a.1.1.1.1
  let b := a.2.1
  let e := a.1.1.2.2.2
  let old := p.2.1.2.1
  let v := p.2.1.1.1.1
  let u := l.make ((v,a.2.2.1.2.2),e.1,b.1.1.1,b.1.1.2.1)
  let al : Alert F := ((b.1.2,u),e.2.2,e.1,a.2.2.2,a.1.2)
  let s : Spot F := (((old.1.1.1,old.2.1,v),e.1),a.1.1.2.1.2.2,e.2.2)
  ((p.1.1.2.1.1,al,v),s,a.1.1.1.2)

theorem fixed_transfer (l : Projector F) : Fixed F (transfer l) := by
  have a := Fixed.var (F:=F) (X:=After F)
  have p := a.fst.fst.fst.fst
  have b := a.snd.fst
  have e := a.fst.fst.snd.snd.snd
  have old := p.snd.fst.snd.fst
  have v := p.snd.fst.fst.fst.fst
  have r := (v.pair a.snd.snd.fst.snd.snd).pair
    (e.fst.pair (b.fst.fst.fst.pair b.fst.fst.snd.fst))
  have al := (b.fst.snd.pair (r.seq l.fixed)).pair
    (e.snd.snd.pair (e.fst.pair (a.snd.snd.snd.pair a.fst.snd)))
  have s := ((old.fst.fst.fst.pair (old.snd.fst.pair v)).pair e.fst).pair
    (a.fst.fst.snd.fst.snd.snd.pair e.snd.snd)
  exact (p.fst.fst.snd.fst.fst.pair (al.pair v)).pair (s.pair a.fst.fst.fst.snd)

def Visit.action (i : Visit z j) (o : Recorder F) (l : Projector F) :=
  actAt z.plan (i.alert o l) i.v i.x (z.a.during j)

theorem Visit.transfer_eq (i : Visit z j) (o : Recorder F) (l : Projector F)
    (h : Valid z b c) : transfer l (i.after o) = i.action o l := by
  simp only [transfer,Visit.after,Visit.opened,Route.response,i.elapsed_eq h]
  rfl

/-! The number of future updates decreases by one exactly on internal steps. This supplies both the alignment and the slot invariant. -/
section
variable {π₀ : Projector F} {d₀ : Detailed F} {u₀ : ActOut F} {τ : Fin z.a.wide → ℕ}

abbrev Child (i : Visit z j) := Look i.w.peel.hubs (hopBack i.x) i.w.peel.parts

def Visit.left (_i : Visit z j) := z.a.stops-(j+2)

theorem Visit.has_child (i : Visit z j) (h : Valid z b c) (d : j+1 < z.a.stops) :
    Nonempty (Child i) := by
  apply i.w.next.inspect
  rw [i.next_stamp]
  exact Track.positive_steps h.toRuns.sound.script _ d

theorem Visit.align (i : Visit z j) (d : j+1 < z.a.stops) :
    i.w.Conforms z.a.ranking ∧ ∀ y : Child i, y.AlignedSteps z.a.ranking i.left := by
  have r := i.ready
  rw [show z.a.stops-(j+1) = i.left+1 from by unfold Visit.left; omega,
    Look.AlignedSteps] at r
  exact r

theorem Visit.enough (i : Visit z j) (d : j+1 < z.a.stops) :
    slotSafe z.level (i.left+1) z.a.wide i.v := by
  rw [show i.left+1 = z.a.stops-(j+1) by unfold Visit.left; omega]
  exact i.safe

theorem Visit.physical (i : Visit z j) (h : Valid z b c) :
    InBounds (spot i.x i.v (z.a.during j) (z.record j)) z.a.capacity ∧
      Between (armed i.x) (Held.view (z.a.during j)) := by
  rw [i.stamp]
  exact physical_attempt h.toRuns.sound i.lt _ _

def Visit.debit (i : Visit z j) (skip : Bool) :=
  debitAt i.x z.a.wide z.level z.a.capacity (z.record j) skip

def Process.testFee (z : Process F) (j : ℕ) :=
  Stream.bill z.a.wide z.a.capacity (z.record j)

def Visit.reserve (i : Visit z j) (p : Detailed F) :=
  p.scanner.reserveAt i.w z.level z.a.capacity i.ρ i.S

def Corr (i : Visit z j) (y : Child i) (r : ActOut F) (τ : Fin z.a.wide → ℕ) (S : Finset ℕ) :=
  Acted i.w y z.level z.a.capacity i.left z.a.ranking (z.record j) r τ S

/-! Every return of the internal decision program carries its own certification of the new data, the price charged and the change in reserve. -/
abbrev Update (F : Type) [Field F] [DecidableEq F] := Code F (After F) (ActOut F)

def Updates (o : Recorder F) (p : Detailed F) (u : Update F) (C : ℕ) :=
  ∀ {z : Process F} {j : ℕ} (i : Visit z j) {b : Forward F} {c : BoardCode F},
    Valid z b c → j+1 < z.a.stops → ∀ y : Child i,
      let r := u.run (i.after o)
      ∃ τ S, Corr i y r.1 τ S ∧
        r.2 + p.scanner.reserveAt y z.level z.a.capacity τ S ≤
          i.reserve p + C*(i.debit r.1.1 + z.testFee j + 1)

theorem combine_update {a b c p d q r t s : ℕ} (h : r ≤ a)
    (l : t + s ≤ p + b*d + c*q) :
    r + t + s ≤ p + (a+b+c)*(d+q+1) := by
  have v₁ := Nat.mul_le_mul_left a (show 1 ≤ d+q+1 by omega)
  have v₂ := Nat.mul_le_mul_left b (show d ≤ d+q+1 by omega)
  have v₃ := Nat.mul_le_mul_left c (show q ≤ d+q+1 by omega)
  rw [Nat.mul_one] at v₁
  rw [add_mul,add_mul]
  omega

set_option maxHeartbeats 1200000 in
theorem update_program (o : Recorder F) (p : Detailed F) (l : Projector F) :
    ∃ (u : Update F) (C : ℕ), Updates o p u C := by
  obtain ⟨a,t,h⟩ := fixed_transfer l
  obtain ⟨m,B,r⟩ := choice_program p
  obtain ⟨e,D,g⟩ := attempt_program F
  refine ⟨t.seq (ActCode e m),a+(p.K+B+1)+D,?_⟩
  intro z j i b c f d y
  have k := i.physical f
  obtain ⟨τ,S,v,w⟩ := act_valid y i.index (i.scheduled o l f) (i.align d).1
    (i.enough d) i.along (height_wide _ _) k.2 (i.live f d) r g k.1
  simp only [Code.run,(h _).1,i.transfer_eq o l f]
  exact ⟨τ,S,v,combine_update (h _).2 w⟩

/-! Projection of a certified revision to the exact set of possibly changed pins and activity, shared by both sparse updaters. -/
section
variable {y₀ : Child i₀} {d₁ : Reserve.Shelf}

theorem revise {y : Look w.peel.hubs (hopBack x) w.peel.parts} (a : Reports w y d₁) :
    ∃ p : Finset (Fin n), ListsAxes d₁ p ∧
      (∀ i ∉ p, w.guide.stage.pin i = y.guide.stage.pin i) ∧
      (∀ i ∉ p, w.guide.active i ↔ y.guide.active i) ∧ y.relabeled ⊆ p := by
  obtain ⟨p,b⟩ := a.listed
  exact ⟨p,b,fun i k => a.pin i (mt (b.has i).mp k),
    fun i k => a.active i (mt (b.has i).mp k),fun i k => (b.has i).mp (a.after i k)⟩

theorem Corr.transition (g : Corr i₀ y₀ u₀ τ S) :
    Rates.Transition i₀.w y₀ (scopeOf i₀.v) (scopeOf u₀.2.1) u₀.2.2.2.1 := by
  obtain ⟨p,r,u,v,_⟩ := revise g.good.changes
  exact ⟨i₀.index.counts,g.good.next.counts,_,p,rfl,r,u,v⟩

theorem Corr.retains (g : Corr i₀ y₀ u₀ τ S) (t : u₀.1 = true) :
    CountsFor y₀ (scopeOf i₀.v) :=
  (i₀.index.quiet y₀ ((g.fast t).still y₀)).counts

def Process.unit (z : Process F) := unitPrice z.a.wide z.level z.a.capacity

theorem Visit.covers (i : Visit z j) :
    z.a.top ≤ i.debit false := by
  have k : z.a.top = i.x.1.1.1.1.1.2 := i.along.rows
  rw [k]
  exact Nat.le_add_right _ _

/-! The revision bit controls both update routines. A shared input contains the ledger, new coefficient and pin arrays, and the exact root and revision lists. -/
abbrev Changed (F : Type) := After F × ActOut F

abbrev Shift (F : Type) := Bool × Rates.Layout × LedgerUpdate F

def Visit.shift (i : Visit z j) (o : Recorder F) (r : ActOut F) : Shift F :=
  (r.1,Rates.arrange z.a,(i.archiveArgs,scopeOf r.2.1,r.2.2.1),i.roots o,r.2.2.2.1)

def scopeInput (F : Type) [Field F] [DecidableEq F] : Code F (Continuation F) PriceIndex :=
  (.pair (.seq .snd (.seq .fst (.seq .fst .fst)))
    (.seq .fst .fst))

def shiftInput (F : Type) [Field F] [DecidableEq F] : Code F (Changed F) (Shift F) :=
  let a : Code F (Changed F) (After F) := .fst
  let d : Code F (Changed F) (Updated F) := .seq .snd .snd
  let u := (a.seq (ledger_port F)).pair
    (((d.seq .fst).seq (scopeInput F)).pair (d.seq (.seq .snd .fst)))
  let l := a.seq (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .snd)))))))
  let k := (a.seq (.seq .fst .snd)).pair (d.seq (.seq .snd (.seq .snd .fst)))
  (.seq .snd .fst : Code F (Changed F) Bool).pair (l.pair (u.pair k))

theorem shift_input (i : Visit z j) (o : Recorder F) (r : ActOut F) (h : Valid z b c) :
    (shiftInput F).run (i.after o,r) = (i.shift o r,0) := by
  simp only [shiftInput,Code.run,ledger_run i o h]
  rfl

/-! Materialize only the revised dummy piles. The loop cost uses the actual size of the revision. -/
abbrev Pins (F : Type) := Mem (Pile F) × Mem ℕ × Ids

abbrev Refill (F : Type) [Field F] [DecidableEq F] :=
  Code F (Pins F) (Mem (Pile F))

def Refills (p : Refill F) (C : ℕ) :=
  ∀ v, (p.run v).1 = replacePins v.1 v.2.1 v.2.2 ∧ (p.run v).2 ≤ C*(v.2.2.1+1)

theorem refill_program (F : Type) [Field F] [DecidableEq F] : ∃ (p : Refill F) (C : ℕ), Refills p C := by
  let T := fun v : Pins F => ((v.2.2.1+1:ℕ):ℝ)
  have b : Budget T := Budget.of_nat (fun _ => Nat.succ_pos _)
  obtain ⟨p,C,r⟩ := paid_replacePins (F:=F) (id (α:=Pins F)) b
    (fun x => Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨p,C,fun v => ⟨(r v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*((v.2.2.1+1:ℕ):ℝ) from (r v).2)

def pinInput (F : Type) [Field F] [DecidableEq F] : Code F (Changed F) (Pins F) :=
  let p : Code F (Changed F) (Position F) := (.seq .fst (.seq .fst (.seq .fst (.seq .fst .fst))))
  let u : Code F (Changed F) (Updated F) := .seq .snd .snd
  (p.seq (.seq .snd (.seq .fst (.seq .fst (.seq .snd .snd))))).pair ((u.seq (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .fst .fst)))))).pair (u.seq (.seq .snd (.seq .snd .fst))))

def Visit.pinArgs (i : Visit z j) (r : ActOut F) : Pins F :=
  (i.h,(scopeOf r.2.1).1.1,r.2.2.2.1)

theorem pin_input (i : Visit z j) (o : Recorder F) (r : ActOut F) :
    (pinInput F).run (i.after o,r) = (i.pinArgs r,0) := rfl

def Visit.refilled (i : Visit z j) (r : ActOut F) :=
  replacePins i.h (scopeOf r.2.1).1.1 r.2.2.2.1

theorem Corr.refills (g : Corr i₀ y₀ u₀ τ S) : Standby y₀ (i₀.refilled u₀) :=
  i₀.fillers.renew y₀ g.good.next.counts.1 g.good.changes

/-! Execute only the selected recorder branch. Its reserve pays both prior clock reads, the new record, and all changes to the priority tree. -/
def changeCalendar (o : Recorder F) : Code F (Shift F) (Initial.Ledger F) :=
  let u : Code F (Shift F) (LedgerUpdate F) := .seq .snd .snd
  .branch .fst ((u.seq .fst).seq o.skip) (u.seq o.step)

def Visit.bank (i : Visit z j) (o : Recorder F) :=
  o.fund i.w z.unit j i.q

def Visit.queryTime (i : Visit z j) (o : Recorder F) :=
  o.queryTime z.a.wide i.x i.q.1

def Saved (i : Visit z j) (o : Recorder F) (y : Child i) (r : ActOut F)
    (q : Initial.Ledger F) (t : ℕ) :=
  Maintains y z.a.start (j+1) q ∧ i.queryTime o + t +
      o.fund y z.unit (j+1) q ≤
    i.bank o + (1+o.rate z.a.wide*(3*i.debit r.1+1))

theorem Corr.calendar (g : Corr i₀ y₀ u₀ τ S) (o : Recorder F) :
    let t := (changeCalendar o).run (i₀.shift o u₀)
    Saved i₀ o y₀ u₀ t.1 t.2 := by
  have a := g.good
  have q := i₀.index.counts
  have u := a.next.counts
  have w := a.factors
  have t := i₀.along.present
  simp only [changeCalendar,Code.run,Visit.shift,zero_add]
  by_cases b : u₀.1 = true
  · rw [ite_eq_left b]
    obtain ⟨m,r⟩ := o.retained i₀.history y₀ q u w (g.fast b) t z.unit
    refine ⟨m,?_⟩
    dsimp only [Visit.queryTime,Visit.bank,Visit.archiveArgs]
    rw [Nat.mul_add (o.rate _),Nat.mul_one]
    omega
  rw [ite_eq_right b]
  obtain ⟨p,l,k,e,x⟩ := revise a.changes
  have m := i₀.listed o
  obtain ⟨f,r⟩ := o.moved (S:=z.unit) (cost:=i₀.debit u₀.1) i₀.history y₀ q u w
    l k e x m.1 m.2.le t a.account
  refine ⟨f,?_⟩
  dsimp only [Visit.queryTime,Visit.bank,Visit.archiveArgs]
  rw [Nat.mul_add (o.rate _),Nat.mul_one]
  omega

/-! Each rate update is computed from the two pin and activity arrays. The full list of rows is inspected only on a charged update. -/
def changeRates (p : Rates.Program F) : Code F (Shift F) Rates.Streams :=
  let a : Code F (Shift F) Rates.Layout := .seq .snd .fst
  let h : Code F (Shift F) (LedgerUpdate F) := .seq .snd .snd
  let d := (h.seq .fst).seq .fst
  let old := d.seq (.seq .snd (.seq .snd (.seq .snd .fst)))
  let fresh := h.seq (.seq .fst (.seq .snd .fst))
  let v := h.seq (.seq .snd .snd)
  .branch .fst ((a.pair old).seq p.steady)
    ((a.pair (old.pair (fresh.pair v))).seq p.step)

def Visit.rateWork (i : Visit z j) (r : ActOut F) :=
  (i.debit r.1 + r.2.2.2.1.1 + 1)*logFactor z.a.wide

theorem Corr.rates (g : Corr i₀ y₀ u₀ τ S) (v : Valid z b c) (f : Rates.Program F)
    (o : Recorder F) :
    let t := (changeRates f).run (i₀.shift o u₀)
    t.1 = Rates.movesAt z.a (j+1) ∧ t.2 ≤ 1 + f.C*i₀.rateWork u₀ := by
  have h := v.toRuns.sound
  simp only [changeRates,Code.run,Visit.shift,Visit.archiveArgs,Initial.ledgerAt,zero_add]
  by_cases b : u₀.1 = true
  · rw [ite_eq_left b]
    obtain ⟨r,q⟩ := f.retained h i₀.stamp i₀.index.counts (g.retains b)
    have t : 1 ≤ i₀.rateWork u₀ := Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _)
    exact ⟨r,Nat.add_le_add_left (q.trans (Nat.le_mul_of_pos_right _ t)) _⟩
  rw [ite_eq_right b]
  obtain ⟨r,q⟩ := f.moved h i₀.stamp i₀.along.present i₀.along.stable g.transition
  have k : z.a.top ≤ i₀.debit u₀.1 := by rw [Bool.eq_false_iff.mpr b]; exact i₀.covers
  refine ⟨r,Nat.add_le_add_left (q.trans ?_) _⟩
  unfold Visit.rateWork
  gcongr

/-! Rebuild the full inductive invariant using a concrete update result and a concrete returned calendar. -/
def Corr.child (g : Corr i₀ y₀ u₀ τ S) (t : j+1 < z.a.stops)
    (r : Maintains y₀ z.a.start (j+1) q) : Visit z (j+1) where
  lt := t
  x := hopBack i₀.x
  stamp := i₀.next_stamp
  U := _
  H := _
  D := _
  L := i₀.w.peel.hubs
  P := i₀.w.peel.parts
  w := y₀
  ρ := τ
  S := S
  v := u₀.2.1
  u := u₀.2.2.1
  e := u₀.2.2.2.1
  q := q
  h := i₀.refilled u₀
  r := (hopBack i₀.x).1.1.1.1.2.2.2
  index := g.good.next
  ready := (i₀.align t).2 y₀
  safe := g.good.slots
  along := i₀.along.next y₀
  coefficients := g.good.factors
  edits := g.good.changes.marked y₀
  history := r
  fillers := g.refills
  row := holdsRow_next y₀

def Visit.combined (i : Visit z j) (r : ActOut F) (q : Initial.Ledger F) : Position F :=
  ((((z.a.launch,z.a.staticMaps z.a.depthLimit),z.kit),j+1),
    (((r.2.1,r.2.2.1,r.2.2.2.1),q,i.refilled r),
      brief (hopBack i.x),(hopBack i.x).1.1.1.1.2.2.2),z.a.beforeBoard (j+1),
    z.hist (j+1),Rates.movesAt z.a (j+1))

end

end

end NR53.Phys.Uncut.Timeline.Track.Incremental
