import NR15.Ages.Wallet
import NR15.Ages.Balances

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

theorem transfer (r : Same t V W) (b : W.valid A t.charge)
    (h : Age t n 1 i V V.marks) : Age t n 1 i W W.marks := by
  obtain ⟨U,z,v,a₁,a₂,a₃,a₄,a₅,h₁,w,l⟩ := h
  rw [← r.marks]
  exact ⟨_,_,_,_,_,_,_,_,h₁,(switch r b).on w,l⟩

theorem clear (h : Age t n 1 i V V.marks) (f : ℕ) :
    cube + stored t V V.chosen ≤ 2*capital t n f * cube := by
  rw [mul_assoc 2,two_mul]
  exact Nat.add_le_add (capital_le t n f _) (h.savings f)

theorem restore (h : Age t n 1 (i+1) W W.marks) (b : 0 < w) (last : w/4 < i+1)
    (f p d D : ℕ) (c : Mem ℕ) (Y : Selection t.pairs) :
    cube + worth t n f p d D W.live.card 0 fresh W W.chosen ≤
      worth t n f p d D w (i+1) c W Y := by
  rw [Ages.zero]
  exact ((clear h _).trans (due b last ..)).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem shrink (x : Period t n w i V) (g : Drop t V W) (X : Selection t.pairs)
    (f p d D : ℕ) (c : Mem ℕ) :
    Period t n W.live.card 0 W ∧
    cube + worth t n f p d D W.live.card 0 fresh W W.chosen ≤
    worth t n f p d D w i c V X + denom t n f p d D * cube := by
  have y := x.past.step (individual g) (Nat.zero_le _)
  refine ⟨.restart y,?_⟩
  rw [Ages.zero]
  have u := (bond_ge t n f p D).trans (denom_ge t n f p d D)
  exact (clear y f).trans ((Nat.mul_le_mul_right _ (by omega :
    2*capital t n f ≤ denom t n f p d D)).trans (Nat.le_add_left ..))


end NR15.Ages
