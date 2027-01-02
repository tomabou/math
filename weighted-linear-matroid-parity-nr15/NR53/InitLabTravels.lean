import NR53.PipitChanges
import NR53.NightingalePublish
import NR53.MynaCosts
import NR53.InitLabBudgetAt

/-! The internal loop starts with a certified position. Its measured allowance depends on the opening credit and the declared schedule of actual events. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Skew Skew.Hubs Wedge Reserve Reserve.Strand Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Track F} {I : Type*} {T : I → ℝ} {n k i j N : ℕ}
  {s : Front.Archive.Wide.Seed F} {x : Cabinet F}
  {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
  {w : Look R a.start P} {A : PriceIndex} {v : Continuation F}
open Phys.Bands Front.Pulse.Journal
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F} {z : Process F}
    {p : Detailed F} {o : Initial.Recorder F} {r : Rates.Program F}

def allowance (p : Detailed F) (o : Initial.Recorder F) (i : Visit z 0) :=
  i.reserve p + o.fund i.w z.unit 0 i.q +
    logFactor z.a.wide * (i.footprint + i.unread + i.w.pulseBase*z.a.top +
      Initial.archiveReserve i.w z.unit + (z.a.wide+1) +
      ∑ j ∈ range z.a.stops, z.budgetAt j)

def Travels (b : Forward F) (c : BoardCode F) (p : Detailed F)
    (o : Initial.Recorder F) (r : Code F (Position F) (OutputPort F)) (C : ℕ) : Prop :=
  ∀ {z : Process F} {J : Issuer F} (i : Visit z 0),
    Valid z b c → Timeline.Full J z.a →
      let e := r.run i.position
      ∃ d, e.1 = publication z.a d ∧ Accurate z.a d ∧
        recordCost d.1 z.a.stops ≤ C*allowance p o i ∧
        e.2 ≤ C*(z.a.eventCosts z.π z.dev z.a.depthLimit b c z.hist + allowance p o i)

end NR53.Phys.Uncut.Timeline.Track.Incremental
