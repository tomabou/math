import NR53.Digits

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gross


open NR53
open scoped Classical
variable {N R H m n d W j l h r b k w u v Q B A M Z t y : ℕ}
  {δ : ℝ}
local notation "L" => logFactor N

local notation "f₀" => N * logFactor N
set_option maxHeartbeats 540000

def area (N R H m : ℕ) := N*R + N*H*m

structure Scale (N R H : ℕ) : Prop where
  pos : 1 ≤ H
  small : 384*H*(384*H) ≤ R
  wide : R ≤ N

theorem log_bound (b : n+2 ≤ (N+2)^k) (g : 0 < k) : logFactor n ≤ 2*k*L := by
  have l : N+2 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have f := b.trans_lt (Nat.pow_lt_pow_left l g.ne')
  rw [←pow_mul] at f
  have h : logFactor n < (L+1)*k := Nat.log_lt_of_lt_pow (by omega) f
  have q := Nat.mul_le_mul_right k (show L+1 ≤ 2*L from by have := logFactor_pos N;omega)
  exact h.le.trans (q.trans_eq (by ring))

theorem log_small (b : n ≤ 20*(N+1)+3*N*N) : logFactor n ≤ 10*L := by
  apply log_bound (k:=5) _ (by decide)
  nlinarith [Nat.zero_le (N^5),Nat.zero_le (N^4),Nat.zero_le (N^3)]

namespace Scale
variable (s : Scale N R H)
include s

theorem hh : H*H ≤ R :=
  (Nat.mul_le_mul (Nat.le_mul_of_pos_left H (by decide : 0 < 384))
    (Nat.le_mul_of_pos_left H (by decide : 0 < 384))).trans s.small

theorem hr : H ≤ R := (Nat.le_mul_of_pos_left _ s.pos).trans s.hh
theorem hn : H ≤ N := s.hr.trans s.wide
theorem rp : 1 ≤ R := s.pos.trans s.hr
theorem np : 1 ≤ N := s.pos.trans s.hn

theorem ab (m : ℕ) : N ≤ area N R H m :=
  (Nat.le_mul_of_pos_right _ s.rp).trans (Nat.le_add_right _ _)
theorem ac (m : ℕ) : 1 ≤ area N R H m := s.np.trans (s.ab m)
theorem am (m : ℕ) : N*m ≤ area N R H m :=
  (Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right _ s.pos)).trans (Nat.le_add_left _ _)

theorem log_width (r : R*W ≤ 3*N*H) : logFactor W ≤ 10*L :=
  log_small ((Nat.le_mul_of_pos_left _ s.rp).trans
    (r.trans ((Nat.mul_le_mul_left _ s.hn).trans (Nat.le_add_left _ _))))

theorem log_mass (r : w ≤ 3*N*R) : logFactor w ≤ 10*L :=
  log_small (r.trans ((Nat.mul_le_mul_left _ s.wide).trans (Nat.le_add_left _ _)))

theorem log_fund : logFactor (N*L) ≤ 4*L := by
  apply log_bound (k:=2) _ (by decide)
  have a : L ≤ N+2 := Nat.log_le_self _ _
  nlinarith [Nat.mul_le_mul_left N a]

theorem padded (m : ℕ) : N*H*(m+1) ≤ area N R H m := by
  have t := Nat.mul_le_mul_left N s.hr
  unfold area
  rw [Nat.mul_succ,add_comm (N*H*m)]
  exact Nat.add_le_add_right t _
end Scale


end NR15.Gross
