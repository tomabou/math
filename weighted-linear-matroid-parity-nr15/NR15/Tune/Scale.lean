import NR15.Tune.Iterate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {R : ℕ} {t : Stage F}

/-- The inputs of the scale computation are only the fixed constants
of the algorithm and the rank scale R. -/
structure Design where
  n : ℕ
  m : ℕ
  c : ℕ

namespace Design
variable (a₀ : Design)

def D := 2^a₀.m
def d := a₀.D*a₀.D
def jump := a₀.c+1024
def ceiling := (4*a₀.jump^2)^a₀.d
def K := (a₀.ceiling+1)*(a₀.c+1024)*(a₀.n+1)*(a₀.d+1)

def Y (R : ℕ) := a₀.jump * (repeatRoot (a₀.m+a₀.m+1) R+1)
def P (R : ℕ) := a₀.Y R ^ 2
def G (R : ℕ) := a₀.K * (a₀.P R)^(a₀.D+2)
def f (R : ℕ) := (a₀.G R)^10
def H (R : ℕ) := (a₀.G R)^5 * R
def N (R s : ℕ) := 100*(a₀.G R)^10*s
def a (R w : ℕ) := (a₀.G R)^4 * w
def b (R w : ℕ) := a₀.a R w+8*a₀.d+16
def B (R w : ℕ) := (a₀.G R)^5*w
def M (R w i : ℕ) := (a₀.G R)^2 * side R w * (a₀.Y R)^i

theorem index : 2^(a₀.m+a₀.m+1) = 2*a₀.d := by
  rw [pow_succ',pow_add];rfl

theorem Plarge (R : ℕ) : a₀.jump^2 ≤ a₀.P R :=
  Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

theorem Ppos (R : ℕ) : 1 ≤ a₀.P R :=
  le_trans (show 0 < a₀.jump^2 by unfold jump;positivity) (a₀.Plarge R)

theorem scale (h : 0 < R) :
    R ≤ (a₀.P R)^a₀.d ∧ (a₀.P R)^a₀.d ≤ a₀.ceiling*R := by
  let q := a₀.m+a₀.m+1
  have l := (root_bounds q R).2
  have o := root_upper q h
  constructor
  · rw [P,← pow_mul,← a₀.index]
    exact l.le.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by unfold jump;omega)) _)
  rw [P,← pow_mul,Y,mul_pow]
  have b := o
  dsimp only [q] at b
  rw [a₀.index] at b
  refine (Nat.mul_le_mul_left _ b).trans_eq ?_
  unfold ceiling
  rw [pow_mul,pow_mul,mul_pow,show (2:ℕ)^2 = 4 by decide]
  ring

end Design


end NR15.Tune
