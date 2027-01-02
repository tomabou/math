import NR15.Root.HighReserve
import NR15.Press.Ready

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable (t : Stage F)
local notation "n₀" => total (size t)
local notation "r₀" => rank (size t)
local notation "h₁" => radius (size t)


def depth := 18*h₁
def batch := 64*h₁
def buffer := n₀ * logFactor n₀

theorem widens : 200 * Study.span t ≤ n₀ :=
  le_trans (by unfold Study.span wide;omega : _ ≤ wide t) (wide_total t)

theorem min_power : 100000000000000*(h₀ t*h₀ t) ≤ r₀ := by
  have q : 100000000000000*(h₀ t*h₀ t) ≤ high t*2097152^2 := by
    have h := h₀_upper t;rw [sq] at h
    unfold high
    omega
  exact q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right _ (logFactor_pos _)) _))

theorem batch_lo : 28*t.rows+5 ≤ batch t * batch t := by
  have h := (h₀_lower t).trans (Nat.pow_le_pow_left (small_h t) _)
  have := t.bounds
  rw [← sq,batch,mul_pow]
  omega

theorem batch_hi : 32*(batch t*batch t) ≤ r₀ := by
  rw [← sq,batch]
  change 32*(64*(h₀ t*stretch t))^2 ≤ high t*(stretch t)^2
  rw [mul_pow,mul_pow,←mul_assoc,←mul_assoc]
  apply Nat.mul_le_mul_right
  have := h₀_upper t
  unfold high
  omega

theorem width_floor : 3*(t.pairs+t.rows) + batch t * batch t + 4 ≤ n₀ := by
  have h := (batch_hi t).trans (sized t).rows
  have w := widens t
  unfold Study.span at w
  have := t.bounds
  omega

theorem buffer_N : n₀ ≤ buffer t := Nat.le_mul_of_pos_right _ (logFactor_pos _)
theorem buffer_small : 165 * Study.span t * logFactor (Study.span t) ≤ buffer t :=
  Nat.mul_le_mul ((Nat.mul_le_mul_right _ (by decide : 165 ≤ 200)).trans (widens t))
    (logFactor_mono (span_le t))

theorem log_buffer : logFactor (buffer t) ≤ 4*logFactor n₀ := by
  have a : logFactor n₀ ≤ n₀+2 := Nat.log_le_self _ _
  have e : buffer t+2 ≤ (n₀+2)^2 := by unfold buffer;nlinarith [Nat.mul_le_mul_left n₀ a]
  have l : n₀+2 < 2^(logFactor n₀+1) := Nat.lt_pow_succ_log_self (by decide) _
  have f := e.trans_lt (Nat.pow_lt_pow_left l (by decide : 2 ≠ 0))
  rw [← pow_mul] at f
  have s : logFactor (buffer t) < (logFactor n₀+1)*2 := Nat.log_lt_of_lt_pow (by omega) f
  have := logFactor_pos n₀
  omega

end Glide
end NR15.Root.High
