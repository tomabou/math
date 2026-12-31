import NR53.OspreyBatch
import NR53.InitLabRecorderEnd
import NR53.RouteClockTheorem
import NR53.DepthInitScan
import NR53.InitLabRateResults

/-! An execution of the existing measured board and relay routines. The proof index contains the complete reference trace. Only the current board and relay state are read. -/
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

structure Route (F : Type) [Field F] [DecidableEq F] where
  a : Track F
  π : Alarm.Relay.Scan F
  dev : Device F
  hist : Mem Alarm.Relay.State

variable {z : Route F}

def Route.request (z : Route F) (j : ℕ) :=
  z.a.combineInput z.π z.dev z.a.depthLimit j (z.hist j).1

def Route.response (z : Route F) (j : ℕ) := (z.a.midBoard z.π z.dev j,z.hist (j+1))

def Route.record (z : Route F) (j : ℕ) := (z.hist (j+1)).2.2.2

def Route.rankCost (z : Route F) (b : Forward F) (c : BoardCode F) (j : ℕ) :=
  (b.run (z.request j)).2 + (c.run (z.a.inputB z.π z.dev j)).2

structure Runs (z : Route F) (b : Forward F) (c : BoardCode F) : Prop where
  source : ∃ J, Timeline.Recorded J z.a
  scan : ∃ k, Alarm.Relay.Performs z.π k
  forward : ∀ j < z.a.stops, (b.run (z.request j)).1 = z.response j
  back : ∀ j < z.a.stops, (c.run (z.a.inputB z.π z.dev j)).1 = z.a.beforeBoard (j+1)
  elapsed_eq : ∀ j < z.a.stops, (z.hist (j+1)).2.1 = elapsed (z.a.states j)
  reports : ∀ j < z.a.stops, Output (dial z.a.start) (z.a.states j) (z.record j)
  dial_eq : ∀ j < z.a.stops, (z.hist j).1.1 = dial z.a.start

theorem runs_of_path (h : Timeline.Recorded J a) (e : Alarm.Relay.Performs π k)
    (u : a.CorePath δ π g a.depthLimit p b c C R) : Runs ⟨a,π,g,R⟩ b c :=
  ⟨⟨_,h⟩,⟨_,e⟩,fun i l => (u.step i l).1,fun i l => (u.step i l).2,
    fun i l => (u.answer i l).1,fun i l => (u.answer i l).2.2,fun i l => (u.rates i l).1⟩

theorem Runs.sound (o : Runs z b c) : z.a.Sound := by
  obtain ⟨_,h⟩ := o.source
  exact h.toSound

theorem Runs.agenda (o : Runs z b c) (t : j < z.a.stops) :
    z.a.agenda z.a.depthLimit j (z.hist j).1 =
      (z.a.staticMaps z.a.depthLimit,(z.hist j).1,(Rates.movesAt z.a j).1,
        (Rates.movesAt z.a j).2,Alarm.deadline (armed (z.a.states j))) := by
  simp only [Track.agenda,← Rates.clock_input (o.dial_eq j t),Rates.toClock]
  rfl

theorem rank_cost (z : Route F) (b : Forward F) (c : BoardCode F) :
    ∑ j ∈ Finset.range z.a.stops, z.rankCost b c j =
      z.a.eventCosts z.π z.dev z.a.depthLimit b c z.hist := rfl

end NR53.Phys.Uncut.Timeline.Track.Incremental
