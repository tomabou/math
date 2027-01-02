import NR53.MartinPosition

/-! A stop has two different clock reads. The first precedes matrix changes. The second uses the elapsed time in the relay answer. -/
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

def Visit.limit (i : Visit z j) := Alarm.deadline (armed i.x)

def Visit.waiting (i : Visit z j) : QueryIn := (z.a.wide,leftTime i.x,i.q.1)

def Visit.reached (i : Visit z j) : QueryIn := (z.a.wide,elapsed i.x,i.q.1)

def Visit.roots (i : Visit z j) (o : Recorder F) := (o.roots.run i.reached).1

def Visit.proposal (i : Visit z j) (o : Recorder F) :=
  offer z.a.wide (i.roots o) (preparedKeys z.seed z.a.start) z.a.start (scopeOf i.v).1.1
    i.q.1.1.2 i.h

def Visit.items (i : Visit z j) (o : Recorder F) := presentTops (i.proposal o)

def Visit.entry (i : Visit z j) := entryBatch z.a.wide i.e i.v i.u

def Visit.patch (i : Visit z j) (o : Recorder F) :=
  forRows z.a.wide (elapsed i.x) i.x.1.1.2.1 i.v i.u i.r (litData i.x.1.1).2.2.2
    (i.items o) (z.record j)

def Visit.exit (i : Visit z j) (o : Recorder F) :=
  exitBatch z.a.wide (i.items o).1 i.v (hopBack i.x).1.1.1.1.2.1 (i.items o).2

def Visit.work (i : Visit z j) (b : Forward F) (c : BoardCode F) (o : Recorder F) :=
  z.rankCost b c j + o.queryTime z.a.wide i.x i.q.1 + amount (i.proposal o) +
    entryPrice i.entry + rowPrice (i.patch o) + exitPrice (i.exit o) + 1

abbrev Opened (F : Type) := (Position F × ℕ) × BoardState F × Alarm.Relay.State

abbrev Shown (F : Type) := (Opened F × Ids) × Ids × Mem (Pile F)

abbrev After (F : Type) := (Opened F × Ids) × Brief F × BoardState F × Mem (Pile F)

def Visit.opened (i : Visit z j) : Opened F := ((i.position,i.limit),z.response j)

def Visit.shown (i : Visit z j) (o : Recorder F) : Shown F :=
  ((i.opened,i.roots o),i.items o)

def Visit.after (i : Visit z j) (o : Recorder F) : After F :=
  ((i.opened,i.roots o),brief (hopBack i.x),z.a.beforeBoard (j+1),(i.items o).2)

structure Stop (b : Forward F) (c : BoardCode F) where
  proc : Process F
  number : ℕ
  visit : Visit proc number
  valid : Valid proc b c

def Stop.time (o : Recorder F) (i : Stop b c) : ℝ := (i.visit.work b c o : ℝ)

theorem stop_budget (o : Recorder F) : Budget (Stop.time (b:=b) (c:=c) o) :=
  Budget.of_nat (fun _ => Nat.succ_pos _)

end NR53.Phys.Uncut.Timeline.Track.Incremental
