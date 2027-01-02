import NR15.Root.HiLimits
import NR15.Root.HighBrief

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable (t : Stage F)
local notation "n₀" => total (size t)
local notation "r₀" => rank (size t)
local notation "h₁" => radius (size t)

local notation "L" => logFactor (total (size t))
variable {k l : ℕ}


theorem expense {C N w : ℕ} (a : C ≤ l+1) (b : w ≤ l) :
    C*logFactor N^w ≤ Epoch.factor l N :=
  Nat.mul_le_mul a (Nat.pow_le_pow_right (logFactor_pos N) b)

theorem dominant {N : ℕ} (b : k ≤ l) : Epoch.factor k N ≤ Epoch.factor l N :=
  expense (Nat.succ_le_succ b) b

theorem fee_floor {N : ℕ} (b : 5 ≤ l) : 4 * logFactor N ≤ Epoch.factor l N :=
  (by simpa using expense (N:=N) (C:=4) (w:=1) (by omega : 4 ≤ l+1) (by omega))

theorem shape_cost (k : ℕ) :
    Epoch.rate δ k (size t) =
      (r₀:ℝ)^δ * ((r₀*n₀*Epoch.factor k n₀ : ℕ) : ℝ) := by
  rw [Epoch.rate,Epoch.unit]
  push_cast
  ring

theorem bigger (k l : ℕ) (v : k ≤ l) :
    Epoch.rate δ k (size t) ≤ Epoch.rate δ l (size t) := by
  rw [shape_cost t,shape_cost t]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (dominant v))) (by positivity)

theorem action_cost (d : 0 ≤ δ) (a : 6 ≤ l) (k : ℕ) :
    rate δ t k ≤ Epoch.rate δ l (size t) * k := by
  have h := min_power t
  have q : 100*(h₀ t*h₀ t) ≤ r₀ := by omega
  have w : 10^12*(h₀ t*h₀ t) ≤ r₀ := by omega
  have z : span t^6 ≤ Epoch.factor l n₀ :=
    (Nat.pow_le_pow_left (logFactor_mono (widens t)) _).trans
      ((one_mul (L^6)).ge.trans (expense (by omega) a))
  rw [shape_cost t,rate,Station.rate,mul_assoc ((r₀:ℝ)^δ),←Nat.cast_mul]
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr q) d) _
    (by positivity) (by positivity)
  rw [Nat.cast_le,mul_right_comm _ k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul w (span_le t)) z)

theorem clean_cost (d : 0 ≤ δ) (a : 5000 ≤ l) :
    Press.bill δ (batch t) (batch t) (buffer t) ≤ Epoch.rate δ l (size t) := by
  have u := batch_hi t
  have b : batch t*batch t ≤ r₀ := by omega
  have v : batch t ≤ r₀ := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (sized t).threshold_pos)).trans b
  have f := expense (N:=n₀) (C:=5000) (w:=2) (by omega : 5000 ≤ l+1) (by omega)
  have h : 1000*(logFactor (buffer t)+1) ≤ 5000*L := by
    have := log_buffer t
    have := logFactor_pos n₀
    omega
  have e : 1000*(logFactor (buffer t)+1)*(batch t*batch t*buffer t) ≤ r₀*n₀*Epoch.factor l n₀ := by
    refine (Nat.mul_le_mul h (Nat.mul_le_mul_right _ b)).trans ?_
    unfold buffer
    refine le_trans ?_ (Nat.mul_le_mul_left _ f)
    exact le_of_eq (by ring)
  rw [shape_cost t,Press.bill,Flag.Panel.fee,←mul_assoc,mul_comm _ ((batch t:ℝ)^δ)]
  have w := (Nat.cast_le (α:=ℝ)).mpr e
  rw [Nat.cast_mul,Nat.cast_mul 1000,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_mul (batch t*batch t),Nat.cast_mul (batch t)] at w
  have b₀ : 0 ≤ ((r₀*n₀*Epoch.factor l n₀ : ℕ):ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left w (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr v) d) b₀)

end Glide
end NR15.Root.High
