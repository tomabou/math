import FastLDMI.TS2.Rates.Total

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

theorem history_cost (m c : ℕ) :
    c*(m+1)^2*root (m+1) ≤ mass m c := by
  rw [mass,mul_assoc c,mul_comm c]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem release_cost (x : Gliding.Epoch.rate γ δ (12*N) ≤ L) (p : 1000000 ≤ L)
    (m : ℕ) : Launch.price γ δ (12*N) m ≤ 2000*L*mass m 0 := by
  have i := Nat.mul_le_mul p (area m 0)
  have t := Nat.mul_le_mul_left (m+1) (space m 0)
  rw [←volume] at t
  have k : (m+1)^2*root (m+1) ≤ mass m 0 := by
    rw [sq,mul_assoc];exact t
  have l := Nat.mul_le_mul x k
  have q : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  unfold Launch.price Activation.movingCost
  linarith only [i,l,q,Nat.zero_le m]

theorem overhead_cost (r : h ≤ L) (p : 1000000 ≤ L) (m : ℕ) :
    Recursive.overhead m h + 1000000*(m+1)^2 ≤ 10000*L*mass m 0 := by
  have i := Nat.mul_le_mul p (area m 0)
  have j := Nat.mul_le_mul r (area m 0)
  have z : 1 ≤ (m+1)^2 := pow_pos (Nat.succ_pos _) _
  unfold Recursive.overhead
  linarith only [i,j,z]

theorem Account.transfer (x : Account q N h C L) (K : Type) [Field K] (s : m ≤ N) :
    Transfer.toll q.kernels.menu K (depth N) m ≤ 1000000*L*mass m 0 := by
  have d : block m ≤ 12*N := by unfold block;have := x.pos;omega
  have z := x.wide d 0 K le_rfl le_rfl le_rfl
  have y := Nat.mul_le_mul_left (2*L*span (block m) 0)
    (show block m+block m+1 ≤ 2*(block m+1) by omega)
  have b := Nat.mul_le_mul_left L (block_mass m 0)
  rw [volume (block m)] at b
  have t := Nat.mul_le_mul x.query (area m 0)
  have u := Nat.mul_le_mul x.coins (area m 0)
  unfold Transfer.toll
  unfold block at *
  linarith only [z,y,b,t,u]

end Rates
end
end FastLDMI.TS2
