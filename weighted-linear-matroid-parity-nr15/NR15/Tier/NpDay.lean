import NR15.Tier.NnDay
import NR15.Tenure.Charges
import NR15.Tune.Computed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Stairs.Gangway
variable {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ} {bs : ι → Port.Book F}
  {os : ι → Direct.Storage F} {cs : ι → Mem ℕ} {ys : ι → Bunch F}
  {A₀ A₁ : Type} {x : ι → A₀} {v : ι → A₁} {T : ι → ℝ} {Q : ι → ℕ}

theorem paced_latest (a : Design) (v : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (inputs ts ss) T Q) :
    Paced F x (fun i => index a (ts i) (ss i)) T Q := by
  have b : Budget T := fun i => (toll_one _).trans (v i)
  have l (i) : (radius (ts i):ℝ) ≤ T i := (toll_radius _).trans (v i)
  have p := a.compute_P b l h.snd
  have c := h.fst.snd.snd.snd.snd.snd.fst
  exact (p.pair c).thenFixed (fixed_latest .left .right a.d) b

theorem paced_cutoff (v : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (fun i => radius (ts i)) T Q) :
    Paced F x (fun i => cutoff (radius (ts i))) T Q := by
  have b : Budget T := fun i => (toll_one _).trans (v i)
  have l (i) : (radius (ts i):ℝ) ≤ T i := (toll_radius _).trans (v i)
  have u := h.thenPaid (Ordinary.Route.SquareRoot.paid_sqrt F _ b l)
  exact (h.pair u).thenFixed (show Fixed F (fun y : ℕ × ℕ => min y.1 (y.2 + 1)) by circuit) b

set_option linter.unusedVariables false in
theorem paced_wide (a : Design) (v : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (inputs ts ss) T Q) :
    Paced F x (fun i => decide (cutoff (radius (ts i)) < (Port.view (ts i) (ss i).b).live.card))
      T Q :=
  ((paced_cutoff v h.snd).pair (paced_live h v)).thenFixed (Fixed.left.lt .right)
    (fun i => (toll_one _).trans (v i))

end NR15.Route
