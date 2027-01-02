import NR15.Terrain.Range
import NR15.Flag.StackHealth
import NR15.Tenure.Both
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

local notation "λ₀" => pitch a t w d

open NR15.Payments NR15.Ages

theorem huge (a : Design) (t : Stage F) :
    1024*(a.n+1) ≤ a.G (radius t) ∧ 1024*(a.d+1) ≤ a.G (radius t) := a.extra _

theorem during (a : Design) (t : Stage F) :
    (a.d+3)*(2*(a.n*radius t)+4) ≤ a.H (radius t)*a.H (radius t) := by
  obtain ⟨e,l⟩ := huge a t
  have p := positive t
  have s : a.G (radius t)*radius t ≤ a.H (radius t) :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have y := Nat.le_mul_of_pos_right (a.G (radius t)) p
  have x := Nat.mul_le_mul_right (radius t) (show 2*a.n+4 ≤ a.G (radius t) by omega)
  rw [add_mul,mul_assoc 2] at x
  exact Nat.mul_le_mul (by omega) (by omega)

theorem day_bound {c : Mem ℕ} (x : Stack.Safe a.d m c)
    (r : Period t a.n w i V) (l : m ≤ i+1) (q : k < a.d+2) :
    c k ≤ H*H/4 :=
  x.period r l (during ..) q

theorem Floor.total (e : Floor a t w n d) (c : 2 ≤ a.c) :
    (a.d+1)*d ≤ a.upper R := by
  have h := e.rank.trans (Nat.mul_le_mul_left _ (radius_bound t).1)
  calc
    _ ≤ (a.d+1)*(a.c*(R*R)) := Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ c))
    _ = _ := by unfold Design.upper;ring

theorem Floor.trials (e : Floor a t w n d) (c : 2 ≤ a.c) :
    (a.d+1)*d ≤ a.f R^a.D := (e.total c).trans (a.trials (positive t))

theorem Site.target (e : Site a t w n) (j : ℕ) : 0 < a.target R w j :=
  Nat.mul_pos (Nat.mul_pos (positive t) (pitch_valid a t w 0).pos) (Nat.pow_pos (a.Ppos _))

theorem factor (a : Design) (t : Stage F) : 1 ≤ a.f (radius t) :=
  Nat.pow_pos (a.Gpos _)


end NR15.Terrain
