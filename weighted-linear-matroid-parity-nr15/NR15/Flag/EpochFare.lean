import NR15.Flag.Epoch

/-! The budget in units of scaled mass. The polylogarithmic
factor and the arbitrary positive power are independent of the
number and sizes of the exchanges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F}

variable {p : Size} {a : Change d e} {Z : ℕ → Fin d.n → F} {π ρ : Table F}


def unit (δ : ℝ) (k : ℕ) (p : Size) : ℝ :=
  factor k (total p) * (rank p:ℝ)^δ

def rate (δ : ℝ) (k : ℕ) (p : Size) : ℝ :=
  unit δ k p * (total p * rank p : ℕ)

def reserve (δ : ℝ) (k : ℕ) (p : Size) : ℝ :=
  rate δ k p * radius p

def charge (δ : ℝ) (k : ℕ) (p : Size) (a : Change d e) : ℝ :=
  unit δ k p * ((total p * rank p + total p * radius p * a.flips.card + a.waste p : ℕ) : ℝ)

theorem factor_pos (k N : ℕ) : 0 < factor k N :=
  Nat.mul_pos (Nat.succ_pos _) (pow_pos (logFactor_pos _) _)

namespace Sized
variable (v : Sized c p)
include v

theorem pos : 0 < total p := v.positive.trans_le v.rows

theorem threshold_pos : 0 < radius p := by
  by_contra! h
  have t := v.threshold
  rw [Nat.eq_zero_of_le_zero h] at t
  simp at t
  exact v.positive.not_ge t.le

theorem cost (d : 0 ≤ δ) (k : ℕ) : 1 ≤ unit δ k p :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (factor_pos ..))
    (Real.one_le_rpow (Nat.one_le_cast.mpr v.positive) d)

theorem ample (d : 0 ≤ δ) (k : ℕ) : 1 ≤ rate δ k p :=
  one_le_mul_of_one_le_of_one_le (v.cost d k)
    (Nat.one_le_cast.mpr (Nat.mul_pos v.pos v.positive))

theorem budget (d : 0 ≤ δ) (k : ℕ) : rate δ k p ≤ reserve δ k p :=
  le_mul_of_one_le_right (zero_le_one.trans (v.ample d k)) (Nat.one_le_cast.mpr v.threshold_pos)

theorem room (b : 0 ≤ δ) (k : ℕ) (a : Change d e) : rate δ k p ≤ Epoch.charge δ k p a :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (zero_le_one.trans (v.cost b k))

end Sized

structure Printed (k : ℕ) (p : Size) (a : Change d e) (Z : ℕ → Fin d.n → F)
    (π : Table F) : Prop where
  stored : Stored d.C (dark d) Z π
  support : Supported π Z a.held
  width : Aux.width π ≤ total p * factor k (total p)
  height : Aux.height π ≤ rank p * factor k (total p)

def Shifted (a : Change d e) (Z : ℕ → Fin d.n → F) (π ρ : Table F) :=
  Updated e.C (dark e) a.L Z π ρ

end NR15.Flag.Aux.Epoch

