import NR53.MartinStop
import NR53.MerlinWitness

/-! Convert bounds on the concrete runs used at a stop to a single uniform budget. The simulation index is never an argument of Code. -/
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
variable {a₁ : I → X} {a₂ : I → Y} {τ : I → ℕ}

theorem pay_step (p : Code F X Y) (C : ℕ)
    (r : ∀ i, (p.run (a₁ i)).1 = a₂ i)
    (t : ∀ i, (p.run (a₁ i)).2 ≤ C*τ i) :
    Paid F a₁ a₂ (fun i => (τ i : ℝ)) :=
  ⟨p,C,fun i => ⟨r i,by dsimp only; exact_mod_cast t i⟩⟩

theorem pay_once (p : Code F X Y)
    (r : ∀ i, (p.run (a₁ i)).1 = a₂ i)
    (t : ∀ i, (p.run (a₁ i)).2 ≤ τ i) :
    Paid F a₁ a₂ (fun i => (τ i : ℝ)) :=
  pay_step p 1 r (by simpa only [one_mul] using t)

theorem on_stops (p : Code F X Y) {x : Stop b c → X} {y : Stop b c → Y}
    (r : ∀ i, (p.run (x i)).1 = y i)
    (t : ∀ i, (p.run (x i)).2 ≤ i.visit.work b c o) : Paid F x y (Stop.time o) :=
  pay_once (τ:=fun i : Stop b c => i.visit.work b c o) p r t

theorem on_units (p : Code F X Y) {x : Stop b c → X}
    {f : X → Y} {fee : X → ℕ} (C : ℕ)
    (r : ∀ t, (p.run t).1 = f t ∧ (p.run t).2 ≤ C*fee t)
    (t : ∀ i, fee (x i) ≤ i.visit.work b c o) :
    Paid F x (fun i => f (x i)) (Stop.time o) :=
  pay_step (τ:=fun i : Stop b c => i.visit.work b c o) p C
    (fun _ => (r _).1) (fun i => (r _).2.trans (Nat.mul_le_mul_left _ (t i)))

theorem entry_args (o : Recorder F) : Paid F (fun i : Stop b c => i.visit.position)
    (fun i => i.visit.entry) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.position) (T:=Stop.time o)
  have d := x.fst.fst.snd.fst.fst.fst.fst
  have q := x.snd.fst.fst.fst
  have v := q.fst
  exact (d.pair q.snd.snd).pair
    ((v.snd.snd.snd.fst.pair v.snd.fst.fst.fst.fst).pair q.snd.fst)

theorem waiting_args (o : Recorder F) : Paid F (fun i : Stop b c => i.visit.position)
    (fun i => i.visit.waiting) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.position) (T:=Stop.time o)
  have w := x.snd.fst
  exact x.fst.fst.snd.fst.fst.fst.fst.pair
    (w.snd.fst.snd.snd.pair w.fst.snd.fst.fst)

theorem dims_args {x : I → Position F} (t : Budget T) :
    Paid F x (fun i => ((((x i).1.1.2.1.1.1.1+1,(x i).1.1.2.1.1.1.2+1),(x i).1.2),
      (x i).1.1.1.1.1.2.2,(x i).2.2.1)) T := by
  have w := Paid.input (F:=F) (a:=x) (T:=T)
  have d := w.fst.fst.snd.fst.fst.fst
  have v := Fixed.inc (F:=F) (X:=ℕ) Fixed.var (Fixed.num 1)
  exact (((d.fst.thenFixed v t).pair (d.snd.thenFixed v t)).pair w.fst.snd).pair
    (w.fst.fst.fst.fst.fst.snd.snd.pair w.snd.snd.fst)

/-! Construct the exact request to the first board program and pass its relay answer through. The budget also counts any repeated timer query. -/
theorem pay_entry (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.position)
      (fun i => i.proc.a.approach i.proc.π i.proc.dev i.number) (Stop.time o) := by
  obtain ⟨p,C,r⟩ := entry_program F
  apply (entry_args o).seq
  have e := on_units (o:=o) (x:=fun i : Stop b c => i.visit.entry) p C r
    (fun i => by unfold Visit.work; omega)
  exact e.congr (fun i => i.visit.enters i.valid)

theorem pay_limit (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.position) (fun i => i.visit.limit) (Stop.time o) := by
  apply (waiting_args o).seq
  refine on_stops o.deadline (fun i => i.visit.expires o) ?_
  intro i
  unfold Visit.work Recorder.queryTime Visit.waiting
  omega

theorem pay_agenda (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.position)
      (fun i => i.proc.a.agenda i.proc.a.depthLimit i.number (i.proc.hist i.number).1)
      (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.position) (T:=Stop.time o)
  have r := x.snd.snd.snd
  have y := x.fst.fst.fst.snd.pair (r.fst.fst.pair
    (r.snd.fst.pair (r.snd.snd.pair (pay_limit o))))
  apply y.congr
  intro i
  rw [i.valid.toRuns.agenda i.visit.lt]
  rw [Visit.limit,i.visit.stamp]
  rfl

theorem pay_request (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.position)
      (fun i => i.proc.request i.number) (Stop.time o) := by
  have d := dims_args (x:=fun i : Stop b c => i.visit.position) (stop_budget o)
  exact (d.pair (pay_entry o)).pair (pay_agenda o)

theorem pay_opened (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.position) (fun i => i.visit.opened) (Stop.time o) := by
  have y : Paid F (fun i : Stop b c => i.proc.request i.number)
      (fun i => i.proc.response i.number) (Stop.time o) := by
    refine on_stops b (fun i => i.valid.forward _ i.visit.lt) ?_
    intro i
    unfold Visit.work Route.rankCost
    omega
  exact (Paid.input.pair (pay_limit o)).pair ((pay_request o).seq y)

/-! Use the elapsed time from the actual forward run to read the second clock. Only the root lists selected by this query are expanded. -/
theorem pay_clock (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.opened)
      (fun i => elapsed i.visit.x) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.opened) (T:=Stop.time o)
  exact x.snd.snd.snd.fst.congr (fun i => i.visit.elapsed_eq i.valid)

theorem pay_roots (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.opened)
      (fun i => i.visit.roots o) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.opened) (T:=Stop.time o)
  have p := x.fst.fst
  have v : Paid F (fun i : Stop b c => i.visit.opened)
      (fun i => i.visit.reached) (Stop.time o) :=
    p.fst.fst.snd.fst.fst.fst.fst.pair ((pay_clock o).pair p.snd.fst.fst.snd.fst.fst)
  apply v.seq
  refine on_stops o.roots (fun _ => rfl) ?_
  intro i
  unfold Visit.work Recorder.queryTime Visit.reached
  omega

theorem pay_proposal (o : Recorder F) :
    Paid F (fun i : Stop b c => (i.visit.opened,i.visit.roots o))
      (fun i => i.visit.proposal o) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => (i.visit.opened,i.visit.roots o))
    (T:=Stop.time o)
  have a := x.fst.fst.fst
  have w := a.snd.fst.fst
  have k := a.fst.fst.snd.fst
  have pins := w.fst.fst.snd.fst.fst.fst.fst
  have pops := w.snd.fst.fst.fst.snd
  have old := a.fst.fst.fst.fst.snd.fst.snd
  exact (k.fst.fst.fst.pair x.snd).pair
    ((k.snd.pair pops).pair (w.snd.snd.pair (old.pair (pins.pair pops))))

theorem pay_shown (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.opened)
      (fun i => i.visit.shown o) (Stop.time o) := by
  obtain ⟨p,C,r⟩ := offer_program F
  apply (Paid.input.pair (pay_roots o)).seq
  have a := on_units (o:=o) (x:=fun i : Stop b c => i.visit.proposal o) p C r
    (fun i => by unfold Visit.work; omega)
  exact Paid.input.pair ((pay_proposal o).seq a)

/-! Update the auxiliary row and the lit entries of the brief from the selected cells. The proof also reconstructs the input to the reverse edits. -/
theorem pay_patch (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.shown o)
      (fun i => i.visit.patch o) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.shown o) (T:=Stop.time o)
  have h := x.fst.fst
  have p := h.fst.fst
  have w := p.snd.fst
  have d := w.fst.fst
  have g := w.snd.fst
  have n := p.fst.fst.snd.fst.fst.fst.fst
  have t := h.seq (pay_clock o)
  have s := (n.pair (t.pair g.snd.fst)).pair d.fst
  have u := d.snd.fst.pair (w.snd.snd.pair g.fst.snd)
  exact s.pair (u.pair (x.snd.pair h.snd.snd.snd.snd.snd))

theorem pay_rows (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.shown o)
      (fun i => repaired (hopBack i.visit.x)) (Stop.time o) := by
  obtain ⟨p,C,r⟩ := rows_program F
  have y := on_units (o:=o) (x:=fun i : Stop b c => i.visit.patch o) p C r
    (fun i => by unfold Visit.work; omega)
  exact (pay_patch o).seq (y.congr (fun i => i.visit.fixedRows o i.valid))

theorem pay_brief (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.shown o)
      (fun i => brief (hopBack i.visit.x)) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.shown o) (T:=Stop.time o)
  have h := x.fst.fst
  have v := h.fst.fst.snd.fst.snd.fst.pair ((h.seq (pay_clock o)).pair (pay_rows o))
  have u := Fixed.var (F:=F) (X:=Brief F × ℕ × (Mem ℕ × Mem F) × Mem F)
  exact v.thenFixed (fixed_renewBrief u.fst u.snd.fst u.snd.snd) (stop_budget o)

abbrev Repaired (F : Type) := Shown F × Brief F

def Visit.restored (i : Visit z j) (o : Recorder F) : Repaired F :=
  (i.shown o,brief (hopBack i.x))

theorem exit_args (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.restored o)
      (fun i => i.visit.exit o) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.restored o) (T:=Stop.time o)
  have p := x.fst.fst.fst.fst.fst
  have n := p.fst.fst.snd.fst.fst.fst.fst
  have v := p.snd.fst.fst.fst.fst
  have d := x.fst.snd
  exact (n.pair d.fst).pair (v.snd.fst.fst.fst.fst.pair
    (x.snd.fst.fst.snd.fst.pair d.snd))

/-! The back program consumes the intermediate board produced by the first program and the edits derived from the repaired row. -/
theorem pay_exit (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.restored o)
      (fun i => i.proc.a.retreat i.proc.π i.proc.dev i.number) (Stop.time o) := by
  obtain ⟨p,C,r⟩ := ScanEnv.exit_program F
  have y := on_units (o:=o) (x:=fun i : Stop b c => i.visit.exit o) p C r
    (fun i => by unfold Visit.work; omega)
  exact (exit_args o).seq (y.congr (fun i => i.visit.leaves o i.valid))

theorem pay_return (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.restored o)
      (fun i => i.proc.a.inputB i.proc.π i.proc.dev i.number) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.restored o) (T:=Stop.time o)
  have a := x.fst.fst.fst
  have l := a.fst.fst.seq (dims_args (stop_budget o))
  exact (l.fst.pair (l.snd.fst.pair a.snd.fst)).pair (pay_exit o)

theorem pay_back (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.restored o)
      (fun i => i.visit.after o) (Stop.time o) := by
  have x := Paid.input (F:=F) (a:=fun i : Stop b c => i.visit.restored o) (T:=Stop.time o)
  have a : Paid F (fun i : Stop b c => i.proc.a.inputB i.proc.π i.proc.dev i.number)
      (fun i => i.proc.a.beforeBoard (i.number+1)) (Stop.time o) := by
    refine on_stops c (fun i => i.valid.back _ i.visit.lt) ?_
    intro i
    unfold Visit.work Route.rankCost
    omega
  exact x.fst.fst.pair (x.snd.pair (((pay_return o).seq a).pair x.fst.snd.snd))

/-! One deterministic front phase, including recording both board states. Only the fields of Position are present at runtime. -/
theorem pay_advance (o : Recorder F) :
    Paid F (fun i : Stop b c => i.visit.position)
      (fun i => i.visit.after o) (Stop.time o) :=
  (pay_opened o).seq ((pay_shown o).seq
    ((Paid.input.pair (pay_brief o)).seq (pay_back o)))

abbrev Advance (F : Type) [Field F] [DecidableEq F] := Code F (Position F) (After F)

def Advances (b : Forward F) (c : BoardCode F) (o : Recorder F) (p : Advance F) (C : ℕ) :=
  ∀ {z : Process F} {j : ℕ} (i : Visit z j), Valid z b c →
    (p.run i.position).1 = i.after o ∧ (p.run i.position).2 ≤ C*i.work b c o

theorem advance_program (b : Forward F) (c : BoardCode F) (o : Recorder F) :
    ∃ (p : Advance F) (C : ℕ), Advances b c o p C := by
  obtain ⟨p,C,t⟩ := pay_advance (b:=b) (c:=c) o
  refine ⟨p,C,?_⟩
  intro z j i v
  have h := t ⟨z,j,i,v⟩
  refine ⟨h.1,?_⟩
  exact_mod_cast (show ((p.run i.position).2:ℝ) ≤ C*(i.work b c o:ℝ) from h.2)

end NR53.Phys.Uncut.Timeline.Track.Incremental
