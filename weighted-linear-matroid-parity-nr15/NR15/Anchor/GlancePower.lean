import NR15.Flag.ShuttleCost
import NR15.Tenure.Charges
import NR15.Anchor.Glance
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
open NR15.Run
variable {U : Type} {xs : ι → U} {T : ι → ℝ} {Q : ι → ℕ} {ts : ι → Stage F}
  {ws ns ds : ι → ℕ} {cs : ι → Mem ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}

theorem fixed_latest_power {α : U → ℕ} {ω : U → Mem ℕ}
    (p : Fixed F α) (w : Fixed F ω) (d : ℕ) :
    Fixed F (fun x => α x ^ latest (α x) (ω x) d) := by
  induction d with
  | zero => exact power p 0
  | succ d ih =>
    have b : Fixed F (fun x => if α x ^ d ≤ ω x d then α x ^ (d+1)
        else α x ^ latest (α x) (ω x) d) :=
      .by_test (NR15.Run.le (power p d) (w.get (.num d))) (power p (d+1)) ih
    exact b.congr fun x => by rw [latest];split <;> rfl

theorem compute_target (a : Design)
    (b : Budget T) (l : ∀ i, (radius (ts i):ℝ) ≤ T i)
    (r : Paced F xs (fun i => radius (ts i)) T Q)
    (w : Paced F xs ws T Q) (c : Paced F xs cs T Q) :
    Paced F xs (fun i => a.target (radius (ts i)) (ws i)
      (latest (a.P (radius (ts i))) (cs i) a.d)) T Q := by
  have p := a.compute_P b l r
  have z := (p.pair c).thenFixed (fixed_latest_power .left .right a.d) b
  have y := (r.pair (Design.compute_cap b r w)).thenFixed (Fixed.left.times .right) b
  exact (y.pair z).thenFixed (Fixed.left.times .right) b

end NR15.Anchor
