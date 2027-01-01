import FastLDMI.Numeric.Dynamic.Scale

/-!
# Candidate growth, number of scales and margin depth

A continuation is justified only by the candidate counts returned by
the last two openings. No monotonicity assumption on these counts is
needed to prove the height bound.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Dispatch Machine Scaling

variable {n M u R D ρ T L s i p q : ℕ}


def limit (R D p : ℕ) := R^D * max 1 p

structure Level (R D L i s p : ℕ) : Prop where
  width : s = 8 * L * R^i
  count : (R^i)^D ≤ max 1 p

namespace Level

theorem first (R D L p : ℕ) : Level R D L 0 (8*L) p :=
  ⟨by simp,by simp⟩

theorem next (lev : Level R D L i s p) (grow : limit R D p < q) :
    Level R D L (i+1) (R*s) q := by
  refine ⟨by rw [lev.width,pow_succ]; ring,?_⟩
  rw [pow_succ',mul_pow]
  exact (Nat.mul_le_mul_left _ lev.count).trans (grow.le.trans (le_max_right _ _))

variable (c : Config n M u R D ρ) (lev : Level R D L i s p) (bound : p ≤ n)
include c lev bound

theorem pow_le : (R^i)^D ≤ n := lev.count.trans (max_le c.pos bound)

theorem iterations : i < bits n := by
  have e : 2^i ≤ n := (Nat.pow_le_pow_left c.ratio _).trans
    ((Nat.le_self_pow c.degree.ne' _).trans (lev.pow_le c bound))
  exact Nat.lt_succ_of_le ((Nat.le_log2 c.pos.ne').mpr e)

theorem height : R*s ≤ stretch R ρ * L := by
  have l := (Nat.pow_le_pow_iff_left c.degree.ne').mp ((lev.pow_le c bound).trans c.enough)
  rw [lev.width]
  calc
    _ ≤ R*(8*L*ρ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)
    _ = _ := by unfold stretch; ring

theorem depth (fits : stretch R ρ * L ≤ M) : R*s ≤ M := (lev.height c bound).trans fits

theorem scale : root (R*s) ≤ stretch R ρ * root L := root_margin c.spos (lev.height c bound)

end Level

theorem count_charge {k : ℕ} (stop : q ≤ limit R D p) (seen : p ≤ k) :
    q ≤ R^D * (1+k) := stop.trans (Nat.mul_le_mul_left _ (by omega))

end FastLDMI.Numeric.Dynamic.Margin
