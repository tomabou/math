import NR15.Root.FareBasis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Measure
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {s r a d L b ℓ : ℕ} {u v C : ℝ}
open NR15.Root.Board (Phase.budget)

def pad (N : ℕ) := 64 * logFactor N
def up (N : ℕ) := N * pad N
def trials (N R g : ℕ) := if g^5 < R then g else g*pad N
def dark (N R : ℕ) := R*pad N

theorem pad_large (N : ℕ) : 64 ≤ pad N := by
  have := logFactor_pos N
  unfold pad; omega
theorem pad_pos (N : ℕ) : 0 < pad N := by have := pad_large N;omega
theorem up_le (N : ℕ) : N ≤ up N := Nat.le_mul_of_pos_right _ (pad_pos _)

theorem roof (N : ℕ) : 8*(up N+3)^2 < 2^(pad N) := by
  let f := logFactor N
  have p : 1 ≤ f := logFactor_pos _
  have x : N+2 < 2^(f+1) := Nat.lt_pow_succ_log_self (by decide) _
  have y : f ≤ N+2 := Nat.log_le_self ..
  have w : up N+3 ≤ 2^(2*(f+1)+7) := by
    have z := Nat.mul_le_mul x.le (y.trans x.le)
    rw [pow_add,mul_comm 2,pow_mul]
    change N * (64*f)+3 ≤ _ * 128
    nlinarith [show 1 ≤ N+2 by omega]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left w 2))
  rw [←pow_mul,show (8:ℕ) = 2^3 by decide,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  change _ < 64*f
  omega

theorem log_up (N : ℕ) : logFactor (up N+1) ≤ pad N := by
  have t := roof N
  have v : up N+1+2 < 2^(pad N) := by nlinarith
  exact (Nat.log_lt_of_lt_pow (by omega) v).le

theorem high (f : R ≤ N) : (3*dark N R+4)*up N < 2^(pad N) := by
  have b : dark N R ≤ up N := Nat.mul_le_mul_right _ f
  exact lt_of_le_of_lt (by nlinarith) (roof N)

end NR15.Root.Measure
