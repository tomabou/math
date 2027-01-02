import NR15.Flag.StackFlow
import NR15.Payments.Cases
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}
open NR15.Ages NR15.Tenure NR15.Boundary
variable {l a w p D : ℕ} {c c' : Mem ℕ} {U : t.Snapshot}
local notation "R" => radius t
local notation "cube" => radius t * radius t * radius t


namespace Stack



variable {z : Sheet t} {E E' : Mem ℕ} {l₁ k₁ H s : ℕ}

theorem daily_floor (t : Stage F) (s k l : ℕ) (V : t.Snapshot) (q₀ : 1 ≤ q) :
    radius t*radius t ≤ daily t s k l q V := by
  have m : 1 ≤ side (radius t) s := Nat.succ_pos _
  exact (Nat.le_mul_of_pos_right _ m).trans
    ((Nat.le_mul_of_pos_right _ q₀).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

theorem cube_floor (t : Stage F) : radius t*radius t ≤ radius t*radius t*radius t :=
  Nat.le_mul_of_pos_right _ (radius_pos t)

theorem Safe.bound (e : Safe d m E) (a : m ≤ s/4+1) (c : (d+3)*(s+4) ≤ H*H)
    (v : i < d+2) : E i ≤ H*H/4 := by
  have w := Nat.mul_le_mul_left (d+3) (show m*4 ≤ s+4 by omega)
  have x := Nat.mul_le_mul_right 4 (e.get v)
  rw [← mul_assoc] at w
  omega

theorem Safe.period (e : Safe d m E) (a : Period t n w i V)
    (q : m ≤ i+1) (c : (d+3)*(2*(n*radius t)+4) ≤ H*H)
    (v : k < d+2) : E k ≤ H*H/4 :=
  e.bound (s:=w) (q.trans (Nat.succ_le_succ a.days))
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (a.twice.trans (Nat.mul_le_mul_left _ a.past.tiny)) 4)).trans c) v

theorem Flow.window (a : Flow d E E' k₁ l₁) (e : Safe d i E)
    (b : Period t n w i V) (q : k₁ ≤ d+3)
    (c : (d+3)*(2*(n*radius t)+4) ≤ H*H) (v : k < d+2) :
    E' k ≤ H*H/4 :=
  (a.next e q).period b le_rfl c v

end Stack
end NR15.Payments

