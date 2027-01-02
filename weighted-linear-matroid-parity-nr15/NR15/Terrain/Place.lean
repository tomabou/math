import NR15.Tune.Limit
import NR15.Tune.Room
import NR15.Stairs.Birth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Terrain


open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Root NR15.Stairs NR15.Tune
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k l h m q n w s y g u v r d z : ℕ} {t : Stage F} {a : Design}
  {V : t.Snapshot} {S₀ : Selection t.rows}
local notation "R" => radius t
local notation "G" => a.G (radius t)
local notation "P" => a.P (radius t)
local notation "N" => a.N (radius t) (span t)
local notation "H" => a.H (radius t)
local notation "A" => a.a (radius t) w
local notation "B" => a.B (radius t) w
local notation "M" => a.M (radius t) w
local notation "L" => cap (radius t) w


def pitch (a : Design) (t : Stage F) (w d : ℕ) : Pitch :=
  ⟨a.N (radius t) (span t),a.H (radius t),a.a (radius t) w,a.P (radius t),cap (radius t) w,a.d,tab 0 (a.d+1) (a.M (radius t) w),d⟩

structure Site (a : Design) (t : Stage F) (w n : ℕ) : Prop where
  rich : cutoff (radius t) < w
  few : w ≤ 2*(a.n * radius t)
  span : n ≤ 2*Tier.Study.span t

structure Floor (a : Design) (t : Stage F) (w n d : ℕ) : Prop extends Site a t w n where
  rows : d ≤ n
  rank : d ≤ 2*t.rows
  labels : n ≤ 4*(2*d+1+t.pairs+1)
  names : t.pairs ≤ n
  even : Even n

local notation "λ₀" => pitch a t w d

theorem positive (t : Stage F) : 0 < radius t := Nat.succ_pos _

theorem pitch_valid (a : Design) (t : Stage F) (w d : ℕ) : (pitch a t w d).Valid := by
  refine ⟨?_,?_⟩
  · exact le_trans (Nat.pow_le_pow_left (show 1024 ≤ a.jump by unfold Design.jump;omega) 2)
      (a.Plarge (radius t))
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem width (q : i ≤ a.d) : λ₀.width i = M i :=
  Eq.trans (ite_eq_left q) (tab_in 0 _ (Nat.lt_succ_of_le q))

theorem Site.room (x : Site a t w n) :
    2*(n+H*H) ≤ N ∧ 13*(n+1) ≤ N ∧ 10*n ≤ N := a.room t x.span

theorem Site.top (x : Site a t w n) :
    Tilt.Limit n N H A (a.b R w) H :=
  a.full (a.usable x.room.1 x.few x.rich (positive t) (Nat.zero_le _))

theorem Site.limit (x : Site a t w n) (i : ℕ) :
    Tilt.Limit n N H A (a.b R w) (λ₀.width i) := by
  by_cases u : i ≤ a.d
  · rw [width u]
    exact a.usable x.room.1 x.few x.rich (positive t) u
  · rw [show λ₀.width i = H from ite_eq_right u];exact x.top

theorem Site.needed (x : Site a t w n) (q : i ≤ a.d) :
    λ₀.width i ≤ λ₀.width (i+1) := by
  by_cases u : i+1 ≤ a.d
  · rw [width q,width u]
    unfold Design.M
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Nat.mul_pos (show 0 < a.jump by unfold Design.jump;omega) (Nat.succ_pos _)) (by omega))
  have e : λ₀.width (i+1) = H := ite_eq_right u
  rw [e]
  exact (x.limit i).small


end NR15.Terrain
