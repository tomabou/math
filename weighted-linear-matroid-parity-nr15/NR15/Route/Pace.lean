import NR15.Route.Test
import NR15.Flag.ShuttleCost
import NR15.Flag.GangRegister
import NR15.Terrain.Delay
import NR15.Digit.Scale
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


theorem span_rate (p : Tools F δ) (a : Design) (t : Stage F) :
    (span t:ℝ) ≤ a.payrate δ t := by
  have l : span t ≤ a.N (radius t) (span t) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans a.spare
  refine (Nat.cast_le.mpr l).trans (le_trans ?_ (a.allotted p.pos p.small))
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (show 1 ≤ (a.G (radius t):ℝ) by exact_mod_cast a.Gpos _))

theorem toll_le (p : Tools F δ) (a : Design) (h : R*R ≤ m) :
    Boundary.toll t ≤ a.allot δ t m := by
  unfold Boundary.toll Design.allot
  rw [mul_assoc,Nat.cast_mul]
  exact mul_le_mul (span_rate p a t) (Nat.cast_le.mpr h) (by positivity) (a.nn p.pos _)

theorem toll_radius (t : Stage F) : (radius t:ℝ) ≤ Boundary.toll t := by
  refine Nat.cast_le.mpr ?_
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Tier.Study.sup t).2.2.1 (Terrain.positive t))

theorem toll_rows (t : Stage F) : (t.rows:ℝ) ≤ Boundary.toll t := by
  refine Nat.cast_le.mpr ?_
  rw [mul_assoc]
  exact (radius_bound t).1.trans (Nat.le_mul_of_pos_left _ (Tier.Study.sup t).2.2.1)

theorem toll_one (t : Stage F) : 1 ≤ Boundary.toll t :=
  le_trans (show 1 ≤ (radius t:ℝ) by exact_mod_cast Terrain.positive t) (toll_radius t)

abbrev time (a : Design) (δ : ℝ) (ts : ι → Stage F) (ms : ι → ℕ) :=
  fun i => a.allot δ (ts i) (ms i)

abbrev depth (ts : ι → Stage F) := fun i => (ts i).limit 1

abbrev inputs (ts : ι → Stage F) (ss : ι → Row F) :=
  fun i => Engine.packet (ts i) (ss i).pack

theorem funded (p : Tools F δ) (a : Design)
    (z : ∀ i, radius (ts i)*radius (ts i) ≤ ms i) : Budget (time a δ ts ms) :=
  fun i => (toll_one _).trans (toll_le p a (z i))

theorem within (ok : a.Ready δ)
    (g : Paced F x v T (fun i => logFactor (36*a.N (radius (ts i)) (span (ts i))))) :
    Paced F x v T (depth ts) :=
  Digit.higher_reserve g (multiplier a) (fun _ => delay ok _)

theorem repost {d : ι → A₁}
    (h : Paced F x (fun i => Engine.packet (ts i) (ss i).pack) T Q) (g : Paced F x d T Q) :
    Paced F x (fun i => Engine.packet (ts i) (d i)) T Q :=
  (h.fst.fst.pair g).pair h.snd


end NR15.Route
