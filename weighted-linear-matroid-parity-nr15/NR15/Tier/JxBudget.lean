import NR15.Tier.HcRoof
import NR15.Tier.IdChoice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid
open Finset Substitute Substitute.Pool Book.Double Rack
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ} {n m N k : ℕ}
  {x : Loom F} {a : Book.Argument F} {y : Labels.Return F} {z : Region}


def initialization (m N : ℕ) := (5*m+1)*(13*N+1)*logFactor (39*N+2)

def audit (s : ℝ) (m N k : ℕ) :=
  Upper.unitFee s * Upper.amount (s-1) (4*m) (64*N) (1+2*k) +
    ((8*m:ℕ):ℝ)*((N:ℝ)+1) + linear s m N + Upper.stake s (64*N) k

def tariff (s : ℝ) (m N k : ℕ) :=
  (((N+1)*(m+1)+initialization m N:ℕ):ℝ) + audit s m N k

theorem audit_nn (e : 2 < s) (m N k : ℕ) : 0 ≤ audit s m N k := by
  have u := Upper.unitFee_nn e
  have v := vault_nn e N
  have l : 0 ≤ Upper.amount (s-1) (4*m) (64*N) (1+2*k) :=
    (by positivity : (0:ℝ) ≤ ((4*m:ℕ):ℝ)*((64*N:ℕ):ℝ)).trans (Upper.enough ..)
  have w := excess_nn (s-1) k
  unfold audit Upper.stake linear
  positivity

theorem tower (e : 2 < s) (m N k : ℕ) :
    (((N+1)*(m+1):ℕ):ℝ) ≤ tariff s m N k :=
  (Nat.cast_le.mpr (Nat.le_add_right ..)).trans (le_add_of_nonneg_right (audit_nn e m N k))

theorem funded (e : 2 < s) (m N k : ℕ) : (N:ℝ)+1 ≤ tariff s m N k := by
  apply le_trans _ (tower e m N k)
  exact_mod_cast Nat.le_mul_of_pos_right (N+1) (Nat.succ_pos m)

theorem startup (h : x.r ≤ 5*m) (g : Ordinary.spanSize x.baseInput ≤ 13*N) :
    Ordinary.HI.runTime x.baseInput ≤ (initialization m N:ℝ) := by
  unfold Ordinary.HI.runTime
  apply Nat.cast_le.mpr
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right h _) (Nat.add_le_add_right g _)) ?_
  apply logFactor_mono
  change 2*x.p+x.r+2*(2*x.p+x.r+1) ≤ 39*N+2
  change x.r+2*x.p ≤ 13*N at g
  omega

theorem initialization_le (e : 2 < s) (k : ℕ)
    (h : x.r ≤ 5*m) (g : Ordinary.spanSize x.baseInput ≤ 13*N) :
    Ordinary.HI.runTime x.baseInput ≤ tariff s m N k :=
  (startup h g).trans ((Nat.cast_le.mpr (Nat.le_add_left ..)).trans
    (le_add_of_nonneg_right (audit_nn e m N k)))

theorem invoice (e : 2 < s)
    (u : (shortPage a).n true ≤ 1+2*(chosen (Labels.count a) y.2.2).card) :
    Roof.bill s z a y ≤ tariff s z.m z.N (chosen (Labels.count a) y.2.2).card := by
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact add_le_add_left (add_le_add
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.sub_le_sub_right u 1)) (by linarith)) (Nat.cast_nonneg _)) _)
      (Upper.unitFee_nn e)) _) (bound e z)) _

end NR53.Recovery.Mid
