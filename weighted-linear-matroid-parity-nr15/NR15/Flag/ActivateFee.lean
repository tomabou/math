import NR15.Flag.ActivateMove
import NR15.Flag.GangPaid
import NR15.Flag.ShuttleCost
import NR15.Tier.MidPaid
import NR15.Tune.Envelope
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR15.Terrain NR15.Tune NR15.Ages NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (radius span)
variable {a : Design} {w d : ℕ}


open NR15.Flag.StaticCost NR15.Run

def fullPay (a : Design) (δ : ℝ) (t : Stage F) :=
  a.allot δ t (radius t*radius t*radius t)

theorem payN (a : Design) (t : Stage F) (dt : 0 < δ) (le : δ ≤ 1) :
    (a.N (radius t) (span t) : ℝ) ≤ fullPay a δ t := by
  have x : 1 ≤ (a.G (radius t):ℝ) := by exact_mod_cast a.Gpos _
  have h : 1 ≤ radius t*radius t*radius t :=
    Nat.mul_pos (Nat.mul_pos (Terrain.positive _) (Terrain.positive _)) (Terrain.positive _)
  refine le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n:=30) x)) ?_
  refine le_trans (a.allotted dt le) ?_
  exact le_mul_of_one_le_right (a.nn dt _) (by exact_mod_cast h)

theorem payR (a : Design) (t : Stage F) (dt : 0 < δ) (le : δ ≤ 1) :
    (radius t : ℝ) ≤ fullPay a δ t := by
  refine le_trans (Nat.cast_le.mpr ?_) (payN _ _ dt le)
  have p := (NR15.Tier.Study.radius_bound t).2.2
  have q := Nat.le_mul_of_pos_left (radius t) (Terrain.positive t)
  exact q.trans ((Nat.le_add_left _ _).trans (p.trans ((Nat.le_mul_of_pos_left _
    (by decide : 0 < 100)).trans a.spare)))

theorem pay_one (a : Design) (t : Stage F) (dt : 0 < δ) (le : δ ≤ 1) :
    1 ≤ fullPay a δ t :=
  le_trans (by exact_mod_cast Terrain.positive t) (payR _ _ dt le)

theorem payD (a : Design) (t : Stage F) (dt : 0 < δ) (le : δ ≤ 1) :
    ((a.d+1:ℕ):ℝ) ≤ fullPay a δ t := by
  refine le_trans (Nat.cast_le.mpr ?_) (payN _ _ dt le)
  have h : a.d+1 ≤ a.G (radius t) :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (a.large _)
  have r : 0 < radius t := Terrain.positive t
  have g : a.G (radius t) ≤ a.H (radius t) := by
    unfold Design.H
    exact (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ r)
  have l := h.trans g
  have p := (a.room (n:=0) t (Nat.zero_le _)).1
  exact l.trans ((Nat.le_mul_of_pos_left _ (show 0 < a.H (radius t) by omega)).trans (by omega))

theorem pay_width (x : Site a t w n) (dt : 0 < δ) (le : δ ≤ 1) (i B : ℕ) :
    envelope δ (a.N (radius t) (span t)) (a.H (radius t))
      ((pitch a t w d).width i) B 0 ≤ fullPay a δ t :=
  (envelope_mono dt (x.limit _).small (le_refl _) (le_refl _)).trans (a.full_cost dt le _)

end NR15.Stairs.Gangway

