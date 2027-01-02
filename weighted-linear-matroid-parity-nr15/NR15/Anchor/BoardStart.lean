import NR15.Root.MdPopCommit
import NR15.Flag.GangStrong
import NR15.Anchor.Double
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option quotPrecheck false

def home (t : Stage F) (h : Pitch) (n : ℕ) (y : Bunch F) (b : Port.Book F) :=
  Pop.beginAt h n t.pairs t.rows y b.1.1 b.2.2.1 (h.d+1) 0 0

def insertMark (b : Port.Book F) (x : Mem Bool) : Port.Book F := ((x,b.1.2),b.2)

def closed (t : Stage F) (h : Pitch) (n : ℕ) (b : Port.Book F) (o : Pop.StopPoint F) :=
  Gangway.endAt n t.pairs h.N h.H h.a o.2.1 (insertMark b o.2.2.1)

def finish (a : Tools F δ) (t : Stage F) (h : Pitch) (n : ℕ) (y : Bunch F) (b : Port.Book F) :=
  closed t h n b ((home t h n y b).exit a.opening)

end NR15.Anchor
