import NR53.MartinRoute
import NR53.RobinBody
import NR53.GuillemotProgram
import NR53.InitLabCapacity

/-! The reference history indexes a proof only. An actual argument holds the static inputs, current index, local arrays, two machine states and a pair of change lists. -/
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

abbrev Kit := (ScanPlan × Basket) × Rates.Layout

abbrev Working (F : Type) :=
  ((Continuation F × Reserve.Strand.Shears F × Ids) × Initial.Ledger F × Mem (Pile F)) ×
    (Brief F × Mem F)

abbrev Position (F : Type) :=
  (((Launch F × Maps) × Kit) × ℕ) × Working F × BoardState F × Alarm.Relay.State × Rates.Streams

structure Process (F : Type) [Field F] [DecidableEq F] extends Route F where
  seed : Front.Archive.Wide.Seed F
  width : ℕ

def Process.level (p : Process F) := scanHeight p.a.wide (44*(p.a.high*p.width))

def Process.plan (p : Process F) :=
  scheme p.a.wide p.level p.a.capacity p.a.start (10*p.width) p.a.ranking

def Process.kit (p : Process F) : Kit :=
  ((p.plan,preparedKeys p.seed p.a.start),Rates.arrange p.a)

structure Valid (p : Process F) (b : Forward F) (c : BoardCode F) : Prop extends
    Runs p.toRoute b c where
  keys : Primitive p.seed p.a.wide (thin p.a.start).2

structure Visit (p : Process F) (j : ℕ) where
  lt : j < p.a.stops
  x : Cabinet F
  stamp : x = p.a.states j
  U : Type
  H : Type
  [finite : Fintype U]
  D : Family F (Fin p.a.wide) U
  L : Hubs D H
  P : H → FamilyOut F (Fin p.a.wide)
  w : Look L x P
  ρ : Fin p.a.wide → ℕ
  S : Finset ℕ
  v : Continuation F
  u : Reserve.Strand.Shears F
  e : Ids
  q : Initial.Ledger F
  h : Mem (Pile F)
  r : Mem F
  index : Carries w p.level p.a.ranking ρ S v
  ready : w.AlignedSteps p.a.ranking (p.a.stops-(j+1))
  safe : slotSafe p.level (p.a.stops-(j+1)) p.a.wide v
  along : Along w p.a.start (10*p.width)
  coefficients : ShearsFor w u
  edits : ScanEnv.Marked w e
  history : Initial.Maintains w p.a.start j q
  fillers : Standby w h
  row : HoldsRow w r

attribute [instance] Visit.finite

variable {z : Process F}

def Visit.working (a : Visit z j) : Working F :=
  (((a.v,a.u,a.e),a.q,a.h),brief a.x,a.r)

def Visit.position (a : Visit z j) : Position F :=
  ((((z.a.launch,z.a.staticMaps z.a.depthLimit),z.kit),j),a.working,
    z.a.beforeBoard j,z.hist j,Rates.movesAt z.a j)

end NR53.Phys.Uncut.Timeline.Track.Incremental
