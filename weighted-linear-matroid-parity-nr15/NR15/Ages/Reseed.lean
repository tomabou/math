import NR15.Ages.Liquid
import NR15.Tenure.Peak
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride
local notation "R" => radius t
local notation "A" => t.array.matrix
variable {U : t.Snapshot} {H K : Selection t.pairs} {b : Port.Book F}

variable {a l w p : ℕ}
local notation "C" => capital t n f
local notation "cube" => radius t * radius t * radius t

open NR15.Tenure
variable {D : ℕ} {c c' : Mem ℕ}
local notation "L" => bond t n f p D
local notation "B" => denom t n f p d D
local notation "s" => side (radius t) w

theorem reseed (r : Period t n w i V) (m : Same t V W) (b : W.valid A t.charge)
    (pp : 0 < p) (small : D < d) (power : R ≤ p^d)
    (too_late : d ≤ latest p c d + D)
    (f : ℕ) (X : Selection t.pairs) :
    Period t n W.live.card 0 W ∧
    cube + worth t n f p d D W.live.card 0 fresh W W.chosen ≤ worth t n f p d D w i c V X := by
  have y := transfer m b r.past
  have y₀ : Age t n 1 0 W W.marks := by
    obtain ⟨_,_,_,_,_,_,_,_,h,g,_⟩ := y
    exact ⟨_,_,_,_,_,_,_,_,h,g,Nat.zero_le _⟩
  refine ⟨.restart y₀,?_⟩
  rw [Ages.zero]
  have a := peak pp small too_late power (show 1 ≤ s from Nat.succ_pos _)
  refine (clear y f).trans (le_trans ?_ (Nat.le_add_left ..))
  rw [bond,mul_assoc (8*capital t n f)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)) a

/-- Committing can change which optimal hidden completion is used. -/
theorem after_commit (e : Tick t V W l) (m : Same t W U) (b : U.valid A t.charge) :
    Tick t V U l := by
  unfold Tick
  rw [← m.marks]
  exact after e (switch m b)

theorem before_commit (r : Same t V W) (b : W.valid A t.charge)
    (y : Next t 1 W W.marks U U.marks k) :
    Next t 1 V V.marks U U.marks k := by
  rw [r.marks]
  exact before (switch r b) y


end NR15.Ages
