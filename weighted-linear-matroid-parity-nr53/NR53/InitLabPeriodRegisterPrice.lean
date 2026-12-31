import NR53.InitLabPeriodPacedExchange
import NR53.SparsePressInvoice

/-! Bound the read tariff by a single input logarithm. The polynomial row scale is used only here, never as a supplied runtime bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
namespace Bound
namespace Reentry
variable {u₁ N₀ : ℕ} {z₀ : Reentry F}

section

structure Size (z₀ : Reentry F) (u N M : ℕ) : Prop where
  pos : 1 ≤ u
  scale : u ≤ M
  total : 120*N ≤ M
  base : 32 ≤ M
  width : z₀.width ≤ N
  slots : z₀.ranges.1.1 ≤ 38*u^12
  count : z₀.source.count ≤ 120*N
  rows : z₀.source.rows ≤ u^12
  span : z₀.span = u^2
  elapsed : z₀.elapsed < u^2+2

theorem slots_factor (s : u₁ ≤ N₀) (b : 32 ≤ N₀) :
    logFactor (38*u₁^12) ≤ 16*logFactor N₀ := by
  have h : N₀+2 < 2^(logFactor N₀+1) := Nat.lt_pow_succ_log_self (by decide) _
  have q : 5 ≤ logFactor N₀ := (by decide : 5 ≤ logFactor 32).trans (logFactor_mono b)
  have a : 38*u₁^12+2 ≤ 2^6 * (N₀+2)^12 := by
    have y := Nat.pow_le_pow_left (show u₁ ≤ N₀+2 by omega) 12
    have w : 0 < (N₀+2)^12 := by positivity
    norm_num
    omega
  have t := a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 12))
  rw [← pow_mul,← pow_add] at t
  have u : logFactor (38*u₁^12) < 6+(logFactor N₀+1)*12+1 :=
    Nat.log_lt_of_lt_pow (by omega)
      (t.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (Nat.lt_succ_self _)))
  omega

namespace Size
variable (h₀ : Size z₀ u₁ N N₀)
include h₀

theorem delay_bound : z₀.delay ≤ 16*logFactor N₀ :=
  (logFactor_mono h₀.slots).trans (slots_factor h₀.scale h₀.base)

theorem tariff : Slim.tariff z₀.saved.1 ≤ 17*logFactor N₀ := by
  change z₀.delay + logFactor z₀.source.count ≤ _
  have a := h₀.delay_bound
  have b₀ := logFactor_mono (h₀.count.trans h₀.total)
  omega

theorem visits : z₀.steps+1 ≤ 8*u₁^12 := by
  have a := h₀.elapsed
  have c := Nat.pow_le_pow_right h₀.pos (by decide : 2 ≤ 12)
  have b₀ : 1 ≤ u₁^2 := Nat.one_le_pow _ _ h₀.pos
  rw [steps,h₀.span]
  omega

end Size

end

/-! Pay for the complete page directory, the sparse index and the reinserted virtual markers at the period scale. -/
section

theorem ledger_math {d a n c t : ℝ} (ad : 1 ≤ d) (pn : 1 ≤ n) (lt : 1 ≤ t)
    (v : 0 ≤ a) (w : a ≤ n) (b₀ : 0 ≤ c) (k : c ≤ 16*t) :
    (38*d+1)*(a+1) + (n+1)*(c+d) + (n+1)*((d+1)*c) ≤ 499*d*n*t^2 := by
  have l : t ≤ d*t := le_mul_of_one_le_left (by linarith) ad
  have u₀ : d ≤ d*t := le_mul_of_one_le_right (by linarith) lt
  have m₀ : 0 ≤ d*n := by positivity
  calc
    _ ≤ 39*d*(2*n) + 2*n*(17*(d*t)) + 2*n*(2*d*(16*t)) := by
      gcongr <;> linarith
    _ = 78*(d*n) + 98*(d*n)*t := by ring
    _ ≤ 78*(d*n)*t^2 + 98*(d*n)*t^2 := add_le_add
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lt))
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    _ ≤ _ := by nlinarith [mul_nonneg m₀ (sq_nonneg t)]

namespace Size
variable (h₀ : Size z₀ u₁ N N₀)
include h₀

theorem book :
    Slim.bookCost z₀.saved.1 ≤ 499*(u₁:ℝ)^12*N₀*(logFactor N₀:ℝ)^2 := by
  have m₀ : N ≤ N₀ := by have := h₀.total;omega
  have d : 1 ≤ (u₁:ℝ)^12 := one_le_pow₀ (Nat.one_le_cast.mpr h₀.pos)
  have b₀ : 1 ≤ (N₀:ℝ) := Nat.one_le_cast.mpr ((by decide : 1 ≤ 32).trans h₀.base)
  have v := slots_factor h₀.scale h₀.base
  have k : (logFactor (38*u₁^12):ℝ) ≤ 16*(logFactor N₀:ℝ) := by exact_mod_cast v
  have t := Restart.books_bound z₀.saved.1 h₀.width h₀.rows (h₀.count.trans h₀.total)
    h₀.slots
  refine t.trans ?_
  rw [Restart.books]
  push_cast
  exact ledger_math d b₀ (Nat.one_le_cast.mpr (logFactor_pos _)) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr m₀) (Nat.cast_nonneg _) k

theorem price_bound :
    z₀.price ≤ 499*(u₁:ℝ)^12*N₀*(logFactor N₀:ℝ)^2 := by
  refine max_le h₀.book ?_
  have y : z₀.width ≤ N₀ := by have := h₀.width;have := h₀.total;omega
  have a : ((z₀.steps+1:ℕ):ℝ) ≤ 8*(u₁:ℝ)^12 := by exact_mod_cast h₀.visits
  have b₀ : 1 ≤ (logFactor N₀:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))
  apply le_trans _ (le_mul_of_one_le_right (by positivity) b₀)
  rw [mul_comm _ (N₀:ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr y)
    (a.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    (by positivity) (by positivity)

end Size

end

end Reentry
end Bound

end NR53.Branched.Rescan.Period
