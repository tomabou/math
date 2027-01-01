import FastLDMI.Window.Weak.Supply
import FastLDMI.Envelope.Profile

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

open Scaling Envelope

theorem logarithm (h : 0 < N) : 2 + Nat.log 2 (4*N) ≤ 4*bits N := by
  have e := Nat.mul_lt_mul_of_pos_left (bits_cover N) (show 0 < 4 by decide)
  rw [show 4*2^bits N = 2^(2+bits N) by rw [pow_add];rfl] at e
  have a := (Nat.log2_lt (show 4*N ≠ 0 by omega)).mpr e
  rw [Nat.log2_eq_log_two] at a
  have := bits_pos N
  omega

def enhanced (γ ε : ℝ) := γ*(8:ℝ)^ε

theorem enhanced_pos (p : 0 < γ) (ε : ℝ) : 0 < enhanced γ ε :=
  mul_pos p (by positivity)

theorem inflated (p : 0 < γ) (q : 0 ≤ ε) (h : 0 < N) :
    TimeSplit.factor γ ε (4*(N+1)) ≤ TimeSplit.factor (enhanced γ ε) ε N := by
  apply Nat.ceil_mono
  rw [enhanced,mul_assoc,←Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply Real.rpow_le_rpow (by positivity) _ q
  exact_mod_cast (show 4*(N+1) ≤ 8*N by omega)

theorem enlarged (p : 0 < γ) (q : 0 ≤ ε) (h : 0 < N) :
    fare γ ε N ≤ 10^28*(1+TimeSplit.factor (enhanced γ ε) ε N)*(bits N)^2 := by
  have a := inflated p q h
  have b := Nat.pow_le_pow_left (logarithm h) 2
  have t : 1 ≤ (bits N)^2 := Nat.pow_pos (bits_pos N)
  have k := Nat.le_mul_of_pos_right (TimeSplit.factor (enhanced γ ε) ε N) t
  unfold fare Flight.rate Flight.price Flight.stamp Flight.tariff Queue.cost Queue.Tray.pay
    Batched.base Batched.rate Batched.price TimeSplit.fee
  ring_nf at b a k ⊢
  omega

end Weak

end
end FastLDMI.Gliding
