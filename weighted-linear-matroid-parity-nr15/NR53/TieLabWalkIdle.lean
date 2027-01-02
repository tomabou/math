import NR53.TieLabSaveTotal
import NR53.FirstScale

/-! A fixed power of the root parameter dominates the progress clock. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}

def duration (u : ℕ) := 10000000*u^13

theorem log_square (k : ℕ) :
    logFactor (k^2) ≤ 4*logFactor k :=
  Launch.log_square (by nlinarith [Nat.zero_le k])

theorem log_row (a : r ≤ u^12) (p : 0 < u) : logFactor r ≤ 512*u := by
  have l := logFactor_mono (a.trans (Nat.pow_le_pow_right p (by decide : 12 ≤ 16)))
  have t₂ := log_square u
  have t₄ := log_square (u^2)
  have t₈ := log_square (u^4)
  have t₁₆ := log_square (u^8)
  rw [← pow_mul,show 2*2=4 from rfl] at t₄
  rw [← pow_mul,show 4*2=8 from rfl] at t₈
  rw [← pow_mul,show 8*2=16 from rfl] at t₁₆
  have h := Front.Pulse.log_linear u
  omega

/-! A real step is required to charge one unit of clock progress. -/
theorem duration_enough (p : 0 < u) (a : r ≤ u^12) :
    15000*r*logFactor r + 2*(96*logFactor r) + 1 < duration u := by
  have b := log_row a p
  have l := Nat.mul_le_mul (Nat.mul_le_mul_left 15000 a) b
  have h : u ≤ u^13 := le_self_pow₀ p (by decide)
  unfold duration
  linarith only [l,b,h,p]

theorem fixed_duration :
    Fixed F (fun y : Port F => duration y.2.1.2.2.2) :=
  (Fixed.num 10000000).times ((Fixed.var (F:=F) (X:=Port F)).snd.fst.snd.snd.snd.seq
    (fixed_power 13))

/-! Pay for every finished-state test through the nominal end of the clock. -/
section
variable (e : Guard.Kit F δ) (z : Solver F δ)

theorem target_floor (p : 0 < u) :
    (u:ℝ)^20*N ≤ target e z u N := by
  have a := ((Nat.cast_le (α:=ℝ)).mpr (extended z N)).trans
    (Route.multiplier_ge (pow_pos p 12) e.pos.le _)
  have b : (N:ℝ) ≤ rate δ u (far z N) (logs e z+2) :=
    a.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans a)
      (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))))
  unfold target price
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left b (by positivity)

theorem idle_bound (p : 0 < u) (s : r+1 ≤ N) :
    (duration u:ℝ)*((r:ℝ)+1) ≤ 10000000*target e z u N := by
  have a : (r:ℝ)+1 ≤ N := by exact_mod_cast s
  have b : (u:ℝ)^13 ≤ (u:ℝ)^20 := by
    exact_mod_cast (Nat.pow_le_pow_right p (by decide : 13 ≤ 20))
  unfold duration
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul b a
    (by positivity) (by positivity)).trans (target_floor e z p)) (by norm_num)

end

end NR53.Branched.Rescan.Outer
