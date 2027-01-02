import NR53.SpeedLogCharge
import NR53.RenumberShift
import NR53.UncutSignals
import NR53.RelayBatch
import NR53.RenumberInitial
import NR53.RelayBillCost
import NR53.RenumberIgnite
import NR53.UncutPowerOn
import NR53.BranchOrderProgram

/-! The scalar reference updates preserve prices and remaining time between two successive jumps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Skew Skew.Hubs Front Front.Look Bands BranchOrder Alarm.Segments
open Alarm hiding range
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {p : Relay.Scan F}
variable {j i k l r c d : ℕ} {b : Bool}
variable {U₀ H₀ : Type} [Fintype U₀] {D₀ : Family F (Fin a.wide) U₀}
  {R₀ : Hubs D₀ H₀} {W₀ : H₀ → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}
open Alarm.Segments
open Alarm.Renumber
variable {x : Relay.Book} {y : Relay.Data} {q : Scanner F}

def referenceState (a : Track F) (j : ℕ) :=
  Relay.model (initial a.start) (signals a.start) (reference a.start) (count a.start j)

def atJump (a : Track F) (j : ℕ) :=
  Relay.model (initial a.start) (signals a.start) (reference a.start) (pulse a.start j)

theorem jump_snapshot (a : Track F) (j : ℕ) :
    (a.atJump j).1 = (a.referenceState j).1 ∧ (a.atJump j).2.2 = (a.referenceState j).2.2 := by
  have e := (copies (z:=a.start) (k₀:=j)).snap (b₀:=initial a.start)
    (k:=rows (dial a.start)+Alarm.cols (dial a.start)) (Nat.le_succ _)
  unfold atJump pulse
  rw [e]
  have r := Relay.replay_state (stage_shape (z:=a.start) (k₀:=j))
    (a.referenceState j) (heldAt a.start j) le_rfl
  exact ⟨r.1,r.2.1⟩

theorem jump_result (a : Track F) (j : ℕ) :
    a.referenceState (j+1) =
      (flow (frontPrice (stageAt a.start j)) (frontSpeed (stageAt a.start j))
        (delta (stageAt a.start j)),frontSpeed (stageAt a.start j),
          (a.referenceState j).2.2-delta (stageAt a.start j)) := by
  rw [← (jump_snapshot a j).2]
  unfold referenceState
  rw [← pulse_next,Relay.model_succ,at_pulse.1,at_pulse.2]
  rfl

theorem jump_legal (v : a.Sound) (l : j < a.stops) :
    Relay.Same (dial a.start) (a.referenceState j).1 (frontPrice (stageAt a.start j)) ∧
    deadline (stageAt a.start j) ≤ (a.referenceState j).2.2 ∧
    Common (dial a.start) (frontPrice (stageAt a.start j)) (frontSpeed (stageAt a.start j))
      (stageAt a.start j).2.1 ∧ 0 < delta (stageAt a.start j) ∧
    Relay.Ready (dial a.start) (stageAt a.start j) (routeOf (stageAt a.start j))
      (a.during j) a.capacity := by
  have e := v.clocks _ (pulse_lt l)
  rw [at_pulse.1,at_pulse.2,pulse_view] at e
  change Relay.Movable (_,_,_) (Relay.shadow (a.atJump j)) (Relay.launch (stageAt a.start j))
    (a.during j) a.capacity (stageAt a.start j) at e
  rw [← (jump_snapshot a j).1,← (jump_snapshot a j).2]
  exact ⟨e.prices,e.left,e.parity,e.positive,e.board⟩

/-! A clock state at a movement boundary stores the same visible prices, remaining time and previous speeds as the reference. -/
def permutation (a : Track F) (d : ℕ) := a.atSource d false

theorem permutes (v : a.Sound) (h : a.preparedOrder d) :
    Renumber.Order (dial a.start) (a.permutation d) := by
  refine ⟨fun i l => (at_limit v h (b:=false) l).1,?_,?_⟩
  · intro i l
    have e := slot_limit v h (b:=false) l
    exact ⟨_,e⟩
  exact fun i l j r e => at_inj v h (b:=false) l r e

theorem tuned_axis (a : Track F) (d j : ℕ) :
    a.tuned d j = axisAt (a.permutation d) (frontSpeed (stageAt a.start j)) := by
  funext b i
  rw [current_eq];cases b <;> rfl

def clockStart (a : Track F) (d : ℕ) :=
  (Relay.beginning (reindex (a.permutation d) (initial a.start))).1

structure Before (a : Track F) (d j : ℕ) (x : Relay.Book) (k : ℕ) : Prop where
  plan : x.1 = dial a.start
  bank : ∃ y, Relay.Agree x y ∧ y.speed = a.previous d j ∧
    Relay.Same x.1 y.price (axisAt (a.permutation d) (a.referenceState j).1) ∧
    y.left = (a.referenceState j).2.2 ∧ Relay.load x.1 y = k

theorem Before.rates (e : a.Before d j x k) : a.beginRates d j x := by
  obtain ⟨y,b,c,_⟩ := e.bank
  exact ⟨e.plan,y,b,c⟩

theorem clock_start_ok (v : a.Sound) (h : a.preparedOrder d) :
    a.Before d 0 (a.clockStart d) 0 := by
  have e : (a.clockStart d).1 = dial a.start :=
    Renumber.Order.plan (A₀:=initial a.start) (permutes v h)
  refine ⟨e,_,Relay.initial _,rfl,?_,rfl,Relay.empty_load _⟩
  rw [e]
  exact fresh_prices _ _

/-! The range updates preserve prices while establishing the exact permuted speeds and a bound on the new stock. -/
structure ArmedClock (a : Track F) (d j : ℕ) (x : Relay.Book) (y : Relay.Data) : Prop where
  plan : x.1 = dial a.start
  agree : Relay.Agree x y
  time : y.left = (a.referenceState j).2.2
  prices : Relay.Same x.1 y.price (axisAt (a.permutation d) (frontPrice (stageAt a.start j)))
  rates : y.speed = a.tuned d j

theorem Before.adjust (v : a.Sound) (h : a.preparedOrder d) (w : j < a.stops)
    (e : a.Before d j x k) (p : Relay.Scan F) :
    ∃ y, a.ArmedClock d j (a.intermediate p d j x) y ∧
      Relay.load (dial a.start) y ≤ k + a.registrations d j := by
  obtain ⟨y,u,r,s,t,g⟩ := e.bank
  have f : Speeds x.1 (a.tuned d j) := by rw [e.plan];exact current_rates a d j
  have c := change_both u f p (a.during j)
  dsimp only at c
  rw [r,g] at c
  obtain ⟨l,_,y',u',s',t',r',g'⟩ := c
  have z : (a.intermediate p d j x).1 = x.1 := l
  refine ⟨y',⟨z.trans e.plan,u',t'.trans t,?_,r'⟩,?_⟩
  · rw [z,s']
    intro b i h'
    rw [s _ _ h']
    rw [e.plan] at h'
    exact (jump_legal v w).1 _ _ ((permutes v h).in_range h')
  rw [e.plan] at g'
  exact g'

theorem ArmedClock.primed (e : a.ArmedClock d j x y)
    (v : a.Sound) (h : a.preparedOrder d) (w : j < a.stops) :
    Primed x.1 (a.permutation d) (stageAt a.start j) y.clocks y.keys x.2.2 x.2.1 := by
  obtain ⟨_,l,t,u,_⟩ := jump_legal v w
  have z : y.speed = axisAt (a.permutation d) (frontSpeed (stageAt a.start j)) :=
    e.rates.trans (tuned_axis ..)
  refine ⟨by rw [e.plan];exact permutes v h,by rw [e.plan];exact stage_shape,
    e.agree.size,e.agree.margin.less (l.trans_eq e.time.symm),e.agree.both,
    Relay.visible e.agree.synced e.prices (by rw [z];intro b i l;rfl),?_,u⟩
  rw [e.plan];exact t

/-! A successful permuted scan returns exactly the physical equality relation and carries the induction invariant to the next stop. -/
def readOut (a : Track F) (d j : ℕ) (x : Relay.Book) (q : Scanner F) :=
  q.run ((x.1,a.permutation d,routeOf (stageAt a.start j),a.during j),
    x.2.2,deadline (stageAt a.start j))

structure Answered (a : Track F) (j : ℕ) (w : Relay.State) (l : ℕ) : Prop where
  correct : w.2.1 = elapsed (hopBack^[j] a.start)
  distinct : Alarm.distinct w.2.2.2
  output : Front.Look.Output (dial a.start) (hopBack^[j] a.start) w.2.2.2
  short : w.2.2.2.1 ≤ l

theorem ArmedClock.after {J : Jump} (e : a.ArmedClock d j x y)
    (v : a.Sound) (h : a.preparedOrder d) (w : j < a.stops)
    (r : Renumber.Step x.1 (a.permutation d) (stageAt a.start j) y.clocks y.keys x.2.1 J k) :
    a.Answered j (Relay.stepNow x J) k ∧
    ∃ m, a.Before d (j+1) (Relay.stepNow x J).1 m ∧ m+k = Relay.load (dial a.start) y := by
  have b := (jump_legal v w).2.1.trans_eq e.time.symm
  obtain ⟨L,o,n⟩ := r.agree e.agree (e.primed v h w) b e.prices
  have t := r.ties
  rw [e.plan,r.correct] at t
  refine ⟨⟨r.correct,r.distinct,⟨stage_shape,t⟩,r.short⟩,_,⟨e.plan,_,o,?_,?_,?_,rfl⟩,?_⟩
  · exact (tuned_axis a d j).symm
  · rw [jump_result]
    intro b i l
    simp only [Renumber.tickAt,r.correct]
  · rw [jump_result]
    simp only [Renumber.tickAt,e.time,r.correct]
  rw [← e.plan];exact n

def clockPrice (a : Track F) := Relay.tariff (dial a.start) a.capacity

theorem ArmedClock.scan (e : a.ArmedClock d j x y)
    (v : a.Sound) (h : a.preparedOrder d) (w : j < a.stops) (t : Works q c) :
    let r := a.readOut d j x q
    ∃ k, Renumber.Step x.1 (a.permutation d) (stageAt a.start j)
      y.clocks y.keys x.2.1 r.1 k ∧ r.2 ≤ c * ((k+1)*a.clockPrice) := by
  have b := (jump_legal v w).2.2.2.2
  rw [← e.plan] at b
  have g := t _ _ _ _ _ _ _ _ _ _ _ (e.primed v h w) b
    (e.agree.fits (w:=a.capacity)) (Nat.cast_le.mpr (Nat.le_add_left _ _))
  obtain ⟨k,r,l⟩ := g
  refine ⟨k,r,?_⟩
  have price : Relay.tariff x.1 a.capacity = a.clockPrice := by rw [e.plan];rfl
  rw [price,scanCost] at l
  exact_mod_cast l

/-! One physical step combines the two range streams and the first-contact program, charging both outputs of that same run. -/
def clockMove (a : Track F) (p : Relay.Scan F) (q : Scanner F) (d j : ℕ) (x : Relay.Book) :=
  let u := a.intermediate p d j x
  Relay.stepNow u (a.readOut d j u q).1

def moveBill (a : Track F) (p : Relay.Scan F) (q : Scanner F) (d j : ℕ) (x : Relay.Book) :=
  1 + a.tuneFee d j + (a.readOut d j (a.intermediate p d j x) q).2

theorem Before.move (e : a.Before d j x k) (v : a.Sound) (h : a.preparedOrder d)
    (w : j < a.stops) (t : Works q c) (p : Relay.Scan F) :
    let z := a.clockMove p q d j x
    ∃ l m, a.Answered j z l ∧ a.Before d (j+1) z.1 m ∧
      m+l ≤ k + a.registrations d j ∧
      a.moveBill p q d j x ≤ 1 + a.tuneFee d j + c*((l+1)*a.clockPrice) := by
  obtain ⟨y,u,n⟩ := e.adjust v h w p
  obtain ⟨l,b,g⟩ := u.scan v h w t
  obtain ⟨r,m,f,z⟩ := u.after v h w b
  exact ⟨l,m,r,f,z.trans_le n,Nat.add_le_add_left g _⟩

def line (a : Track F) (p : Relay.Scan F) (q : Scanner F) (d : ℕ) : ℕ → Relay.State
  | 0 => (a.clockStart d, Relay.empty)
  | j+1 => a.clockMove p q d j (a.line p q d j).1

def feeAt (a : Track F) (p : Relay.Scan F) (q : Scanner F) (d j : ℕ) :=
  a.moveBill p q d j (a.line p q d j).1

def answersAt (a : Track F) (p : Relay.Scan F) (q : Scanner F) (d j : ℕ) :=
  (a.line p q d (j+1)).2.2.2

def clockCeiling (a : Track F) :=
  a.tuneCap + a.stops + (1728*(a.high*a.cols)+a.stops)*a.clockPrice

/-! Telescoping the actual stock covers all extracted registrations and every reported equality over the whole line. -/
theorem clock_charge {c P B f l m k t S j b U : ℕ}
    (h : B + c*(k*P) ≤ j + S + c*((U+j)*P)) (e : m+l ≤ k+t)
    (v : b ≤ 1 + f + c*((l+1)*P)) :
    B+b + c*(m*P) ≤ j+1 + (S+f) + c*((U+t+(j+1))*P) := by
  have q := Nat.mul_le_mul_left c (Nat.mul_le_mul_right P e)
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at q h v ⊢
  omega

theorem line_invariant (v : a.Sound) (h : a.preparedOrder d) (t : Works q c)
    (p : Relay.Scan F) (l : j ≤ a.stops) :
    ∃ m, a.Before d j (a.line p q d j).1 m ∧
      m + ∑ i ∈ range j, (a.answersAt p q d i).1 ≤ ∑ i ∈ range j, a.registrations d i ∧
      (∑ i ∈ range j, a.feeAt p q d i) + c*(m*a.clockPrice) ≤
        j + (∑ i ∈ range j, a.tuneFee d i) +
          c*(((∑ i ∈ range j, a.registrations d i)+j)*a.clockPrice) := by
  induction j with
  | zero => exact ⟨0,clock_start_ok v h,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨k,s,b,u⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨r,m,y,o,g,z⟩ := s.move v h l t p
    simp only [sum_range_succ]
    refine ⟨m,o,?_,clock_charge u g z⟩
    have w : (a.answersAt p q d j).1 ≤ r := y.short
    omega

theorem line_result (v : a.Sound) (h : a.preparedOrder d) (t : Works q c)
    (p : Relay.Scan F) (l : j < a.stops) :
    a.beginRates d j (a.line p q d j).1 ∧
    ∃ r, a.Answered j (a.line p q d (j+1)) r := by
  obtain ⟨m,b,_⟩ := line_invariant v h t p l.le
  obtain ⟨r,_,y,_⟩ := b.move v h l t p
  exact ⟨b.rates,r,y⟩

/-! An input-independent price multiplier controls the full line, including additional work at simultaneous contacts. -/
theorem line_total (v : a.Sound) (h : a.preparedOrder d) (t : Works q c) (p : Relay.Scan F) :
    (∑ i ∈ range a.stops, (a.answersAt p q d i).1) ≤ 1728*(a.high*a.cols) ∧
    (∑ i ∈ range a.stops, a.feeAt p q d i) ≤ (c+1)*a.clockCeiling := by
  obtain ⟨m,_,s,u⟩ := line_invariant v h t p (j:=a.stops) le_rfl
  have g := total_register v h
  refine ⟨(Nat.le_add_left _ m).trans (s.trans g),?_⟩
  refine (Nat.le_add_right _ _).trans (u.trans ?_)
  have r := Nat.add_le_add (Nat.add_le_add (le_refl a.stops) (tune_total v h))
    (Nat.mul_le_mul_left c (Nat.mul_le_mul_right a.clockPrice
      (Nat.add_le_add_right g a.stops)))
  apply le_trans r
  unfold clockCeiling
  rw [Nat.add_mul c 1,one_mul,Nat.mul_add c (a.tuneCap+a.stops)]
  omega

/-! The per-step port carries only the mutable bank, two command streams, permutation, routes, pending frame and scalar deadline. -/
section

abbrev MoveInput (F : Type) := Segments.Batch F × Mem ℕ × Routing × ℕ

def moveInput (a : Track F) (d j : ℕ) (x : Relay.Book) : MoveInput F :=
  (a.tuneInput d j x,a.permutation d,routeOf (stageAt a.start j),deadline (stageAt a.start j))

structure MoveCase (F : Type) [Field F] [DecidableEq F] where
  track : Track F
  depth : ℕ
  pos : ℕ
  book : Relay.Book
  rates : track.beginRates depth pos book

namespace MoveCase

def args (i : MoveCase F) := i.track.moveInput i.depth i.pos i.book
def middle (p : Relay.Scan F) (i : MoveCase F) :=
  i.track.intermediate p i.depth i.pos i.book
def read (p : Relay.Scan F) (q : Scanner F) (i : MoveCase F) :=
  i.track.readOut i.depth i.pos (middle p i) q
def bill (p : Relay.Scan F) (q : Scanner F) (i : MoveCase F) : ℝ :=
  i.track.moveBill p q i.depth i.pos i.book

theorem adjust_paid (p : Relay.Scan F) (q : Scanner F) :
    Paid F args (middle p) (bill p q) := by
  have a := Paid.input (a:=args (F:=F)) (F:=F) (T:=bill p q)
  have e := paid_both (X:=book (F:=F)) p (fun i => i.track.previous i.depth i.pos)
    (fun i => i.track.tuned i.depth i.pos) (fun i => i.track.during i.pos)
    (fun i => i.rates.2) (fun i => by rw [i.rates.1];exact current_rates i.track i.depth i.pos)
  refine a.fst.seq (e.mono ?_)
  intro i
  rw [i.rates.1]
  unfold bill moveBill tuneFee
  exact Nat.cast_le.mpr (by omega)

end MoveCase

end

/-! Uniform executable code for each physical step. The bound uses the actual cost of the chosen scanned output. -/
section

namespace MoveCase

theorem output_paid (p : Relay.Scan F) (q : Scanner F) :
    Paid F args (fun i => i.track.clockMove p q i.depth i.pos i.book) (bill p q) := by
  have f := Paid.input (a:=args (F:=F)) (F:=F) (T:=bill p q)
  have b : Budget (bill p q) := by
    intro i
    unfold bill moveBill
    simp only [Nat.cast_add,Nat.cast_one];exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have u := adjust_paid p q
  have w := f.snd
  have r := (u.fst.pair (w.fst.pair (w.snd.fst.pair f.fst.fst.snd))).pair
    (u.snd.snd.pair w.snd.snd)
  have s : Paid F args (fun i => (read p q i).1) (bill p q) := by
    refine r.seq ⟨q,1,fun i => ⟨rfl,?_⟩⟩
    rw [Nat.cast_one,one_mul]
    exact Nat.cast_le.mpr (Nat.le_add_left ..)
  exact (u.pair s).thenFixed Relay.fixed_step b

end MoveCase

theorem clock_step_code (p : Relay.Scan F) (q : Scanner F) :
    ∃ (s : Code F (MoveInput F) Relay.State) (C : ℕ),
      ∀ (a : Track F) (d j : ℕ) (x : Relay.Book), a.beginRates d j x →
        let y := s.run (a.moveInput d j x)
        y.1 = a.clockMove p q d j x ∧ y.2 ≤ C * a.moveBill p q d j x := by
  obtain ⟨s,C,t⟩ := MoveCase.output_paid p q
  refine ⟨s,C,fun a d j x e => ?_⟩
  obtain ⟨u,b⟩ := t ⟨a,d,j,x,e⟩
  refine ⟨u,?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact b

end

/-! One code works for all line lengths and initial dimensions. Each returned state is used verbatim as the next input bank. -/
abbrev ClockCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (MoveInput F) Relay.State

def accumulated (a : Track F) (s : ClockCode F) (d : ℕ) (R : ℕ → Relay.State) :=
  ∑ j ∈ range a.stops, (s.run (a.moveInput d j (R j).1)).2

structure ClockPath (a : Track F) (s : ClockCode F) (d C : ℕ) (R : ℕ → Relay.State) : Prop where
  start : R 0 = (a.clockStart d, Relay.empty)
  step : ∀ j < a.stops, (s.run (a.moveInput d j (R j).1)).1 = R (j+1)
  valid : ∀ j < a.stops, ∃ r, a.Answered j (R (j+1)) r
  rates : ∀ j < a.stops, a.beginRates d j (R j).1
  contacts : ∑ j ∈ range a.stops, (R (j+1)).2.2.2.1 ≤ 1728*(a.high*a.cols)
  spent : a.accumulated s d R ≤ C*a.clockCeiling

theorem line_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (s : ClockCode F) (C : ℕ), ∀ (a : Track F) (d : ℕ),
      a.Sound → a.preparedOrder d → ∃ R, a.ClockPath s d C R := by
  obtain ⟨p,_⟩ := Relay.engine F
  obtain ⟨q,c,b⟩ := Renumber.engine F
  obtain ⟨s,L,u⟩ := clock_step_code p q
  refine ⟨s,L*(c+1),fun a d v h => ?_⟩
  let R := a.line p q d
  have e (j) (l : j < a.stops) := line_result v h b p l
  have y (j) (l : j < a.stops) := u a d j (R j).1 (e j l).1
  obtain ⟨x,w⟩ := line_total v h b p
  refine ⟨R,rfl,fun j l => (y j l).1,fun j l => (e j l).2,fun j l => (e j l).1,x,?_⟩
  rw [Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ w)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j l => (y j (mem_range.mp l)).2

/-! Build the entire initial permutation from the thin launch. The omitted numeric matrices are never needed by prefix search. -/
section

abbrev StartPort (F : Type) := Launch F × ℕ

def startInput (a : Track F) (d : ℕ) : StartPort F := (a.launch,d)

def clockOpening (a : Track F) (d : ℕ) :=
  a.opening + buildTime (BranchOrder.chart a.wide a.start) d

def clockOrder (a : Track F) (d : ℕ) := bundle (BranchOrder.chart a.wide a.start) d

variable {I : Type*} {A : I → Track F} {D : I → ℕ} {T : I → ℝ}

theorem clock_order_paid (h : ∀ i, (A i).preparedOrder (D i)) (f : Budget T)
    (e : ∀ i, ((A i).clockOpening (D i):ℝ) ≤ T i) :
    Paid F (fun i => (A i).startInput (D i)) (fun i => (A i).clockOrder (D i)) T := by
  let X := fun i => (A i).startInput (D i)
  have y := Fixed.var (F:=F) (X:=StartPort F)
  have b := y.fst.snd.fst
  have u := (((y.fst.fst.snd.fst.pair b.fst.fst.fst.fst.fst.snd).pair
    (b.fst.fst.fst.fst.snd.fst.pair b.snd)).pair y.snd).paid X f
  have r := paid_order (F:=F) (fun i => BranchOrder.chart (A i).wide (thin (A i).start)) D
    (fun i => h i) (T:=T) (fun i =>
      (Nat.cast_le.mpr (Nat.le_add_left _ (A i).opening)).trans (e i))
  exact u.seq r

end

end NR53.Phys.Uncut.Timeline.Track
