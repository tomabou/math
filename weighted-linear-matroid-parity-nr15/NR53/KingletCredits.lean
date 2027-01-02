import NR53.MynaCosts
import NR53.PipitChanges
import NR53.InitLabBudgetAt

/-! A charged update may read all rows. Each such update consumes one unit of pulse potential and that unit pays for precisely this row term. -/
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
variable {π₀ : Projector F} {d₀ : Detailed F} {u₀ : ActOut F} {τ : Fin z.a.wide → ℕ}
variable {y₀ : Child i₀} {d₁ : Reserve.Shelf}

section
variable {g₀ : Refill F} {u₁ : Update F} {C₀ K₀ : ℕ}

def Visit.pulses (i : Visit z j) := i.w.pulseBase * z.a.top

def Visit.baseCells (i : Visit z j) :=
  i.footprint + i.unread + archiveReserve i.w z.unit

def Visit.credits (i : Visit z j) := i.baseCells + 4*i.pulses

theorem Visit.debit_le (i : Visit z j) (t : Bool) :
    i.debit t ≤ penalty t * z.a.top +
      43000*((z.record j).1 + ratePairs z.a.wide (z.a.states j) + 1) *
      (logFactor z.a.wide+1)^2*z.unit := by
  have eq : i.x.1.1.1.1.1.2 = z.a.top := i.along.rows.symm
  rw [← i.stamp,← eq]
  cases t
  · rw [show penalty false = 1 from rfl,one_mul]
    exact renewal_bound ..
  have h : 0 < z.unit := by unfold Process.unit unitPrice; omega
  change 1 ≤ _
  exact Nat.succ_le_of_lt (by positivity)

theorem Corr.pulse (g : Corr i₀ y₀ u₀ τ S) (d : j+1 < z.a.stops)
    (r : Maintains y₀ z.a.start (j+1) q) :
    i₀.debit u₀.1 + z.testFee j + (z.record j).1 + 1 + (g.child d r).pulses ≤
      i₀.pulses + z.budgetAt j := by
  have t := Nat.mul_le_mul_right z.a.top g.loss
  rw [add_mul] at t
  have v := i₀.debit_le u₀.1
  change _ + y₀.pulseBase*z.a.top ≤ _
  unfold Visit.pulses Process.budgetAt Process.testFee
  unfold Process.unit at v
  omega

theorem Corr.cells (g : Corr i₀ y₀ u₀ τ S) (o : Recorder F) (d : j+1 < z.a.stops)
    (r : Maintains y₀ z.a.start (j+1) q) :
    i₀.footprint + amount (i₀.proposal o) + u₀.2.2.2.1.1 + (g.child d r).baseCells ≤
      i₀.baseCells + 3*i₀.debit u₀.1 := by
  have t := archive_charge (S:=z.unit) (cost:=i₀.debit u₀.1)
    (d:=u₀.2.2.2.1) y₀ i₀.along.present g.good.factors
    (i₀.listed o).2.le g.good.account
  have v := i₀.withdraw o y₀
  rw [(i₀.listed o).2] at t
  change _ + (u₀.2.2.2.1.1 + u₀.2.2.1.2.1.1 +
    unopened y₀ z.a.start (preparedKeys z.seed z.a.start) + archiveReserve y₀ z.unit) ≤ _
  unfold Visit.baseCells
  omega

end

/-! The two changes of time and activity and the sparse refill are run on the same outputs. The remaining operations are projections and a single increment. -/
abbrev AfterCode (F : Type) [Field F] [DecidableEq F] := Code F (Changed F) (Position F)

def assemble (o : Recorder F) (f : Rates.Program F) (l : Refill F) : AfterCode F :=
  let a : Code F (Changed F) (After F) := .fst
  let st := (a.seq (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst .fst)))))).pair (a.seq (nextIndex F))
  let q := (shiftInput F).seq (changeCalendar o)
  let v := (shiftInput F).seq (changeRates f)
  let u : Code F (Changed F) (Updated F) := .seq .snd .snd
  let z := (u.seq .fst).pair ((u.seq (.seq .snd .fst)).pair (u.seq (.seq .snd (.seq .snd .fst))))
  let w := z.pair (q.pair ((pinInput F).seq l))
  let b := a.seq (.seq .snd .fst)
  let d := w.pair (b.pair (b.seq (.seq .fst (.seq .fst (.seq .snd (.seq .snd .snd))))))
  let e := (a.seq (.seq .snd (.seq .snd .fst))).pair ((a.seq (.seq .fst (.seq .fst (.seq .snd .snd)))).pair v)
  st.pair (d.pair e)

def Visit.booked (i : Visit z j) (o : Recorder F) (r : ActOut F) :=
  (changeCalendar o).run (i.shift o r)

def Visit.flows (i : Visit z j) (o : Recorder F) (f : Rates.Program F) (r : ActOut F) :=
  (changeRates f).run (i.shift o r)

theorem assemble_run (i : Visit z j) (o : Recorder F) (f : Rates.Program F)
    (r : ActOut F) (h : Valid z b c) {l : Refill F} (w : Refills l C)
    (a : (i.flows o f r).1 = Rates.movesAt z.a (j+1)) :
    (assemble o f l).run (i.after o,r) =
      (i.combined r (i.booked o r).1,
        2 + ((i.booked o r).2 + (l.run (i.pinArgs r)).2 + (i.flows o f r).2)) := by
  unfold Visit.flows at a
  simp only [assemble,Code.run,next_index,shift_input i o r h,pin_input,a,
    (w _).1,zero_add,add_zero]
  rfl

/-! A single scalar estimate for the update, recorder, refill and rate programs. Their reserves occur once on each side. -/
section
variable {g₀ : Refill F} {u₁ : Update F} {C₀ K₀ : ℕ}

def transitionRate (A B D E : ℕ) := A + 3*B + D + E + 4

theorem transition_cost {A B D E a b c d e q s s' x x' r t h L : ℕ}
    (v : 1 ≤ L) (l : r ≤ B*L)
    (w : a + s' ≤ s + A*(d+t+1))
    (u : q + b + x' ≤ x + (1+r*(3*d+1)))
    (p : c ≤ D*(h+1))
    (y : e ≤ 1 + E*((d+h+1)*L)) :
    q + (a + (2 + (b+c+e))) + (s'+x') ≤
      (s+x) + transitionRate A B D E * L * (d+h+t+1) := by
  let N := d+h+t+1
  have n : N = d+h+t+1 := rfl
  have j := Nat.le_mul_of_pos_left N v
  have g := Nat.mul_le_mul_left A (show d+t+1 ≤ L*N by omega)
  have k := Nat.mul_le_mul_left D (show h+1 ≤ L*N by omega)
  have i := Nat.mul_le_mul l (show 3*d+1 ≤ 3*N by unfold N; omega)
  rw [show B*L*(3*N) = 3*B*(L*N) by ring] at i
  have m := Nat.mul_le_mul_left E (Nat.mul_le_mul_left L
    (show d+h+1 ≤ N by unfold N;omega))
  rw [mul_comm L (d+h+1)] at m
  rw [transitionRate,mul_assoc]
  change _ ≤ s+x + (A+3*B+D+E+4)*(L*N)
  rw [add_mul,add_mul,add_mul,add_mul]
  omega

def Visit.ticket (i : Visit z j) (r : ActOut F) :=
  i.debit r.1 + r.2.2.2.1.1 + z.testFee j + 1

def Visit.funds (i : Visit z j) (p : Detailed F) (o : Recorder F) :=
  i.reserve p + i.bank o

def moveRate (o : Recorder F) (f : Rates.Program F) (A D : ℕ) :=
  transitionRate A (3*o.C+1) D f.C

/-! Regroup the sparse costs and the accounting invariants for a single execution, including the cost of the decision. -/
abbrev Move (F : Type) [Field F] [DecidableEq F] := Code F (After F) (Position F)

def move (o : Recorder F) (f : Rates.Program F) (l : Refill F) (u : Update F) : Move F :=
  .seq (.pair .id u) (assemble o f l)

theorem move_run (h : Valid z b c) (i : Visit z j) (o : Recorder F) (f : Rates.Program F)
    (w : Refills g₀ C) (e : (u₁.run (i.after o)).1 = u₀)
    (a : (i.flows o f u₀).1 = Rates.movesAt z.a (j+1)) :
    (move o f g₀ u₁).run (i.after o) =
      (i.combined u₀ (i.booked o u₀).1,
        (u₁.run (i.after o)).2 +
          (2 + ((i.booked o u₀).2 + (g₀.run (i.pinArgs u₀)).2 + (i.flows o f u₀).2))) := by
  simp only [move,Code.run,e,zero_add,assemble_run i o f u₀ h w a]

set_option maxHeartbeats 1000000 in
theorem Corr.charge (g : Corr i₀ y₀ u₀ τ S) (h : Valid z b c) (d : j+1 < z.a.stops)
    (f : Rates.Program F) (o : Recorder F) (w : Refills g₀ C) (p : Detailed F)
    (e : (u₁.run (i₀.after o)).1 = u₀)
    (a : (u₁.run (i₀.after o)).2 + p.scanner.reserveAt y₀ z.level z.a.capacity τ S ≤
      i₀.reserve p + K*(i₀.debit u₀.1 + z.testFee j + 1)) :
    ∃ r : Maintains y₀ z.a.start (j+1) (i₀.booked o u₀).1,
      let i := g.child d r
      let t := (move o f g₀ u₁).run (i₀.after o)
      t.1 = i.position ∧ i₀.queryTime o + t.2 + i.funds p o ≤
        i₀.funds p o + moveRate o f K C * logFactor z.a.wide * i₀.ticket u₀ := by
  obtain ⟨r,t⟩ := g.calendar o
  obtain ⟨v,l⟩ := g.rates h f o
  refine ⟨r,?_⟩
  rw [move_run h i₀ o f w e v]
  exact ⟨rfl,transition_cost (logFactor_pos _) (o.rate_le le_rfl) a t (w _).2 l⟩

/-! Charging the two matrix batches, sparse reads and all the changes. The bound uses no information about future decisions. -/
def Visit.frontUnits (i : Visit z j) (o : Recorder F) :=
  i.footprint + amount (i.proposal o) + (z.record j).1 + 1

theorem Corr.credits (g : Corr i₀ y₀ u₀ τ S) (o : Recorder F) (d : j+1 < z.a.stops)
    (r : Maintains y₀ z.a.start (j+1) q) :
    i₀.frontUnits o + i₀.ticket u₀ + (g.child d r).credits ≤
      i₀.credits + 4*z.budgetAt j := by
  have a := g.pulse d r
  have e := g.cells o d r
  unfold Visit.frontUnits Visit.ticket Visit.credits
  omega

theorem Visit.last_credit (i : Visit z j) (o : Recorder F) :
    i.frontUnits o ≤ i.credits + (z.a.wide+1) + z.budgetAt j := by
  have t := i.withdraw_last o
  unfold Visit.frontUnits Visit.credits Visit.baseCells Process.budgetAt
  omega

/-! The internal program returns the actual successor position, along with an amortized estimate that keeps both the numerical and data-structure accounts. -/
def Moves (o : Recorder F) (p : Detailed F) (m : Move F) (C : ℕ) : Prop :=
  ∀ {z : Process F} {j : ℕ} (i : Visit z j) {b : Forward F} {c : BoardCode F},
    Valid z b c → j+1 < z.a.stops →
      let a := m.run (i.after o)
      ∃ (v : Visit z (j+1)) (t : ℕ),
        a.1 = v.position ∧
        i.queryTime o + a.2 + v.funds p o ≤ i.funds p o + C*logFactor z.a.wide*t ∧
        i.frontUnits o + t + v.credits ≤ i.credits + 4*z.budgetAt j

set_option maxHeartbeats 1200000 in
theorem move_program (o : Recorder F) (p : Detailed F) (f : Rates.Program F)
    (l : Projector F) : ∃ m C, Moves o p m C := by
  obtain ⟨u,A,a⟩ := update_program o p l
  obtain ⟨k,D,h⟩ := refill_program F
  refine ⟨move o f k u,moveRate o f A D,?_⟩
  intro z j i b c v t
  obtain ⟨y⟩ := i.has_child v t
  obtain ⟨τ,S,g,w⟩ := a i v t y
  obtain ⟨r,m,n⟩ := g.charge v t f o h p (u₁:=u) rfl w
  exact ⟨g.child t r,_,m,n,g.credits o t r⟩

end

end NR53.Phys.Uncut.Timeline.Track.Incremental
