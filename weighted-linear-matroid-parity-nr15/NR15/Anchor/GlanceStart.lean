import NR15.Anchor.BoardStart
import NR15.Terrain.Mass
import NR15.Terrain.Rise
import NR15.Tenure.Latest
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
open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Port.view t b).chosen
local notation "Z₀" => (Port.view t b).marks
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w

def attemptAt (a : Design) (t : Stage F) (w n d j : ℕ) (y : Bunch F) (b : Port.Book F) :=
  Pop.beginAt (pitch a t w d) n t.pairs t.rows y b.1.1 b.2.2.1 j
    (a.f (radius t)) (a.target (radius t) w j)

def attempt (a : Design) (t : Stage F) (w n d : ℕ) (clocks : Mem ℕ)
    (y : Bunch F) (b : Port.Book F) :=
  attemptAt a t w n d (latest (a.P (radius t)) clocks a.d) y b

theorem permission
    (floor : Floor a t w n d)
    (fresh : Fresh (a.P R) a.d clocks)
    (safe : ∀ (u : Mem ℕ) i e, i ≤ a.d →
      Stack.Flow a.d y.2.2 u i e → u i ≤ a.H R*a.H R/4) :
    Pop.Permit (h₀) n t.pairs t.rows (B₀) clocks y :=
  ⟨fun _ i => floor.pop i,fresh,safe⟩

end NR15.Anchor
