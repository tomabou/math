import NR53.SpeedFlowTheorem
import NR53.EditCountTheorem
import NR53.ClockShortMarks
import NR53.DeltaTablesShift

/-! The middle membership tape already is the physical routing key tape, including the source and default cells. -/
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
variable {π : Relay.Scan F} {γ : Device F} {J : Issuer F} {δ : ℝ}
variable {I : Type*} {A : I → Track F} {D S : I → ℕ} {T : I → ℝ}

theorem mark_axis (q : Look R₀ (a.states j) W₀) (i : Fin a.wide) :
    markAt (rootMap (stageAt a.start j)) i.val = (q.guide.stage.pin i).val := by
  classical
  let _ : Fintype H₀ := Fintype.ofSurjective R₀.ofAxis (fun k => ⟨_,R₀.own k⟩)
  exact (follows_pin (EchoCheck.powered q.state) i).symm.trans
    (q.state.root.pin q.view i)

theorem route_marks (v : Recorded J a) (h : Relay.Performs π c) (e : j < a.stops)
    (γ : Device F) :
    (routeOf (stageAt a.start j)).2.2 = a.stageLabels π γ j := by
  obtain ⟨U,H,s,D,R,W,⟨q⟩⟩ := Cruise.covers v.toSound e
  have l := reconstructed (g₃:=γ) v h e.le
  have t := marks_stage q l (a.frame j)
  have z : (stageAt a.start j).1.1.1.1 = a.wide := q.state.root.data.length
  have b : (reduced (a.dockAt π γ j)).2.2.1+1 = a.wide+1 := (stop_dims v h e).2
  funext i
  change tab 0 ((stageAt a.start j).1.1.1.1+1)
    (fun i => if i = 0 then 0 else markAt (rootMap (stageAt a.start j)) (i-1)+1) i = _
  rw [z]
  by_cases g : i < a.wide+1
  · rw [tab_in _ _ g]
    cases i with
    | zero => exact t.zero.symm
    | succ i =>
      have u := Nat.lt_of_succ_lt_succ g
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      exact (congrArg Nat.succ (mark_axis q ⟨i,u⟩)).trans (t.axis ⟨i,u⟩).symm
  rw [tab_out _ _ (Nat.le_of_not_lt g)]
  unfold stageLabels labels
  rw [b,tab_out _ _ (Nat.le_of_not_lt g)]

/-! The two physical axis maps depend only on the original dimensions. They are allocated once at initialization. -/
abbrev RowMaps := Mem ℕ × Mem ℕ

def rowMaps (a : Track F) : RowMaps :=
  (tab 0 (a.top+1) (fun j => if j = a.top then 0 else j+1),
   tab 0 a.wide (fun i => i+1))

theorem route_parts (v : Recorded J a) (h : Relay.Performs π c) (e : j < a.stops)
    (γ : Device F) :
    routeOf (stageAt a.start j) =
      (a.rowMaps.1,a.rowMaps.2,(a.midBoard π γ j).1.1) := by
  have g : (stageAt a.start j).1.1.1 = (a.wide,a.top) := by
    change (a.states j).1.1.1.1.1 = _
    rw [states,dims]
    exact Prod.ext v.toSound.axes rfl
  refine Prod.ext ?_ (Prod.ext ?_ (route_marks v h e γ))
  · simp only [routeOf,mapped,g,rowMaps]
  simp only [routeOf,mapped,g,rowMaps]

theorem rows_paid (v : ∀ i, Opening (A i) (T i)) :
    Paid F (fun i => (A i).launch) (fun i => (A i).rowMaps) T := by
  have y := Fixed.var (F:=F) (X:=Launch F)
  have x := Fixed.var (F:=F) (X:=Launch F × ℕ)
  have m := y.snd.fst.fst.fst.fst.fst.fst.snd
  have h := x.snd.inc (.num 1)
  have w := ((x.snd.eq (x.fst.seq m)).by_test (.num 0) h)
  have b := Opening.funds v
  exact ((m.inc (.num 1)).payTab (.num 0) w _ b (fun i => (v i).depth)).pair
    (y.fst.snd.fst.payTab (.num 0) h _ b (fun i => (v i).width))

/-! The empty edit history is initialized by writing the physical owner array and counting it once. -/
section
open Held.Online.Flex

theorem zero_board_paid (v : ∀ i, Opening (A i) (T i)) :
    Paid F (fun i => (A i).launch) (fun i => (A i).beforeBoard 0) T := by
  let X i := (A i).launch
  have y := Fixed.var (F:=F) (X:=Launch F)
  have f := y.snd.fst.fst.fst.fst.fst
  have c (i) : (((A i).start.1.1.1.1.1.1+1:ℕ):ℝ) ≤ T i := by
    rw [(v i).sound.axes]
    exact (v i).length
  have b := Opening.funds v
  have r := paid_names f.fst.fst f.snd.fst X b c
  have n := y.fst.snd.fst.inc (.num 1)
  have m := f.fst.snd.inc (.num 1)
  have a := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Mem ℕ)
  have g := Fixed.var (F:=F) (X:=((ℕ × ℕ) × Mem ℕ) × ℕ)
  have h := ((n.pair m).paid X b).pair r
  have l := h.seq (paid_census (p₁:=Prod.snd) a.fst.snd a.fst.fst
    (g.fst.snd.get g.snd) _ b (fun i => (v i).length))
  exact (r.pair l).pair (Opening.initial_desk v)

end

/-! One uniform initialization builds the static maps, membership ledger, matrix desk and both banks of the event clock. -/
abbrev Maps := RowMaps × BranchOrder.Output
abbrev StartResult (F : Type) := Maps × BoardState F × Relay.State

def staticMaps (a : Track F) (d : ℕ) : Maps := (a.rowMaps,a.clockOrder d)
def firstBoard (a : Track F) (d : ℕ) : StartResult F :=
  (a.staticMaps d,a.beforeBoard 0,a.clockStart d,Relay.empty)

theorem initialize_paid (v : ∀ i, (A i).Sound) (h : ∀ i, (A i).preparedOrder (D i))
    (e : ∀ i, ((A i).clockOpening (D i):ℝ) ≤ T i) :
    Paid F (fun i => (A i).startInput (D i)) (fun i => (A i).firstBoard (D i)) T := by
  have w (i) : Opening (A i) (T i) :=
    ⟨v i,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (e i)⟩
  have f := Paid.input (F:=F) (a:=fun i => (A i).startInput (D i)) (T:=T)
  have z := clock_first_paid v h e
  have r := f.fst.seq (rows_paid w)
  have b := f.fst.seq (zero_board_paid w)
  exact (r.pair z.fst).pair (b.pair z.snd)

abbrev StartCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (StartPort F) (StartResult F)

theorem initialize_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : StartCode F) (C : ℕ), ∀ (a : Track F) (d : ℕ), a.Sound → a.preparedOrder d →
      (p.run (a.startInput d)).1 = a.firstBoard d ∧
      (p.run (a.startInput d)).2 ≤ C*a.clockBuild d := by
  let U := {x : Track F × ℕ // x.1.Sound ∧ x.1.preparedOrder x.2}
  obtain ⟨p,C,b⟩ := initialize_paid (A:=fun i : U => i.val.1) (D:=fun i => i.val.2)
    (fun i => i.property.1) (fun i => i.property.2) (fun _ => le_rfl)
  refine ⟨p,C*70,fun a d v h => ⟨(b ⟨(a,d),v,h⟩).1,?_⟩⟩
  rw [Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left C (clock_opening_bound v d))
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (b ⟨(a,d),v,h⟩).2

/-! The clock consumes the just-computed frame and physical membership array. Wiring uses only fixed product projections. -/
abbrev Agenda := Maps × Relay.Book × Segments.Stream × Segments.Stream × ℕ

def agenda (a : Track F) (d j : ℕ) (x : Relay.Book) : Agenda :=
  let w := a.tuneInput d j x
  (a.staticMaps d,x,w.1.1.2,w.2,deadline (stageAt a.start j))

abbrev Routed (F : Type) := BoardState F × Agenda

def wire (F : Type) [Field F] [DecidableEq F] : Code F (Routed F) (MoveInput F) :=
  let b : Code F (Routed F) (BoardState F) := .fst
  let w : Code F (Routed F) Agenda := .snd
  let maps := w.seq .fst
  let pair := maps.seq .fst
  let key := (b.seq .fst).seq .fst
  let frame := (b.seq .snd).seq .snd
  let route := (pair.seq .fst).pair ((pair.seq .snd).pair key)
  let perm := ((maps.seq .snd).seq .snd).seq .snd
  let book := (w.seq .snd).seq .fst
  let orders := (w.seq .snd).seq .snd
  let y := (book.pair (orders.seq .fst)).pair frame
  let v := (orders.seq .snd).seq .fst
  let lim := (orders.seq .snd).seq .snd
  (y.pair v).pair (perm.pair (route.pair lim))

theorem wire_run (v : Recorded J a) (h : Relay.Performs π c) (e : j < a.stops)
    (γ : Device F) (d : ℕ) (x : Relay.Book) :
    (wire F).run (a.midBoard π γ j,a.agenda d j x) = (a.moveInput d j x,0) := by
  unfold moveInput
  rw [route_parts v h e γ]
  rfl

/-! Fusing the sparse matrix updater and the range clock. The intermediate matrix is returned for the adaptive local phase. -/
abbrev Going (F : Type) := BoardInput F × Agenda
abbrev Forward (F : Type) [Field F] [DecidableEq F] :=
  Code F (Going F) (BoardState F × Relay.State)

def combined (b : BoardCode F) (s : ClockCode F) : Forward F :=
  let t : Code F (Going F) (Routed F) := (.pair (.seq .fst b) .snd)
  t.seq (.pair .fst (.seq (wire F) s))

def combineInput (a : Track F) (π : Relay.Scan F) (γ : Device F) (d j : ℕ)
    (x : Relay.Book) : Going F :=
  (a.inputA π γ j,a.agenda d j x)

theorem combined_run (v : Recorded J a) (h : Relay.Performs π c) (e : j < a.stops)
    {b : BoardCode F} (u : (b.run (a.inputA π γ j)).1 = a.midBoard π γ j)
    (s : ClockCode F) (d : ℕ) (x : Relay.Book) :
    let z := s.run (a.moveInput d j x)
    (combined b s).run (a.combineInput π γ d j x) =
      ((a.midBoard π γ j,z.1),(b.run (a.inputA π γ j)).2+z.2) := by
  simp only [combined,combineInput,Code.run,u,wire_run v h e,Nat.add_zero,Nat.zero_add]

def eventCosts (a : Track F) (π : Relay.Scan F) (γ : Device F)
    (d : ℕ) (b : Forward F) (t : BoardCode F) (R : ℕ → Relay.State) :=
  ∑ j ∈ range a.stops, ((b.run (a.combineInput π γ d j (R j).1)).2 +
    (t.run (a.inputB π γ j)).2)

theorem event_split (v : Recorded J a) (h : Relay.Performs π c)
    {b : BoardCode F} (u : ∀ j < a.stops, (b.run (a.inputA π γ j)).1 = a.midBoard π γ j)
    (s : ClockCode F) (d : ℕ) (t : BoardCode F) (R : ℕ → Relay.State) :
    a.eventCosts π γ d (combined b s) t R =
    a.replayTime π γ b t + a.accumulated s d R := by
  unfold eventCosts replayTime accumulated
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j l => ?_
  have e := mem_range.mp l
  rw [combined_run v h e (u j e)]
  exact add_right_comm ..

/-! A common coexecution statement: numeric panels are used in order, with the retreat edits supplied only after the clock answer. -/
def coreCost (a : Track F) (δ : ℝ) (d : ℕ) := a.boardCost δ + (a.streamCost d:ℝ)

structure CorePath (a : Track F) (δ : ℝ) (π : Relay.Scan F) (γ : Device F) (d : ℕ)
    (p : StartCode F) (x : Forward F) (y : BoardCode F) (C : ℕ) (R : ℕ → Relay.State) : Prop where
  start : (p.run (a.startInput d)).1 = (a.staticMaps d,a.beforeBoard 0,R 0)
  step : ∀ j < a.stops,
    (x.run (a.combineInput π γ d j (R j).1)).1 = (a.midBoard π γ j,R (j+1)) ∧
    (y.run (a.inputB π γ j)).1 = a.beforeBoard (j+1)
  answer : ∀ j < a.stops, (R (j+1)).2.1 = elapsed (hopBack^[j] a.start) ∧
    Alarm.distinct (R (j+1)).2.2.2 ∧
    Front.Look.Output (dial a.start) (hopBack^[j] a.start) (R (j+1)).2.2.2
  rates : ∀ j < a.stops, a.beginRates d j (R j).1
  contacts : ∑ j ∈ range a.stops, (R (j+1)).2.2.2.1 ≤ 1728*(a.high*a.cols)
  cost : (((p.run (a.startInput d)).2 + a.eventCosts π γ d x y R:ℕ):ℝ) ≤ C * a.coreCost δ d

theorem core_add {t r w E G L : ℕ} (v : a.Sound) (g : 0 < δ)
    (p : t ≤ E*a.clockBuild d) (b : (r:ℝ) ≤ G*a.boardCost δ)
    (s : w ≤ L*a.clockCeiling) :
    ((t+(r+w):ℕ):ℝ) ≤ (↑(E+G+L*26000):ℝ)*a.coreCost δ d := by
  have e : 0 ≤ a.boardCost δ :=
    mul_nonneg (zero_le_one.trans (Windows.Pending.one_scale g.le v.fit.live)) (by positivity)
  have t' : (t:ℝ) ≤ (E:ℝ)*a.clockBuild d := by exact_mod_cast p
  have w' : (w:ℝ) ≤ (L:ℝ)*26000*a.clockArea := by
    have y := s.trans (Nat.mul_le_mul_left L (clock_ceiling_bound v))
    rw [← Nat.mul_assoc] at y
    exact_mod_cast y
  unfold coreCost streamCost
  push_cast
  apply le_trans (add_le_add t' (add_le_add b w'))
  rw [add_mul,add_mul]
  simp only [mul_add]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) E) e,
    mul_nonneg (by positivity : (0:ℝ) ≤ L*26000) e,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) G) (Nat.cast_nonneg (α:=ℝ) (a.clockBuild d)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) G) (Nat.cast_nonneg (α:=ℝ) a.clockArea),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) E) (Nat.cast_nonneg (α:=ℝ) a.clockArea),
    mul_nonneg (by positivity : (0:ℝ) ≤ L*26000) (Nat.cast_nonneg (α:=ℝ) (a.clockBuild d))]

/-! Joint P.19 programs, conditional only on the local editing instructions, the speed intervals and a scalar deadline at each stop. -/
theorem core_programs (J : Issuer F) (γ : Device F) (r : Relay.Performs π c) (g : 0 < δ) :
    ∃ (p : StartCode F) (x : Forward F) (y : BoardCode F) (C : ℕ),
    ∀ (a : Track F) (d : ℕ), Selected J a → a.Sparse (16*a.high) → a.preparedOrder d →
    ∃ R, a.CorePath δ π γ d p x y C R := by
  obtain ⟨p,E,e⟩ := initialize_code F
  obtain ⟨s,L,l⟩ := line_program F
  obtain ⟨b,y,G,u⟩ := board_programs J γ r g
  refine ⟨p,combined b s,y,E+G+L*26000,?_⟩
  intro a d f w h
  have z := f.toFull.recorded
  have v := z.toSound
  obtain ⟨q,t⟩ := e a d v h
  obtain ⟨R,o⟩ := l a d v h
  obtain ⟨j,B⟩ := u a f w
  refine ⟨R,?_,?_,?_,o.rates,o.contacts,?_⟩
  · rw [o.start];exact q
  · intro i k
    rw [combined_run z r k (j i k).1]
    exact ⟨congrArg (Prod.mk (a.midBoard π γ i)) (o.step i k),(j i k).2⟩
  · intro i k
    obtain ⟨_,m⟩ := o.valid i k
    exact ⟨m.correct,m.distinct,m.output⟩
  rw [event_split z r (fun i k => (j i k).1)]
  exact core_add v g t B o.spent

end NR53.Phys.Uncut.Timeline.Track
