import FastLDMI.TS2.Rates.Pieces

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

theorem mass_zero (m c : ℕ) : mass m 0 ≤ mass m c := by
  rw [volume,volume]
  exact Nat.mul_le_mul_left _ (span_mono le_rfl (Nat.zero_le _))

theorem Account.ask_ok (x : Account q N h C L) (K : Type) [Field K] (c : ℕ) (s : m ≤ N) :
    ask q.kernels.menu K q.menu δ N h c m (plainE L m) (plainT L m) ≤
      calls N L*mass m c := by
  have j := x.plain m
  have g := history_cost m c
  have t := x.transfer K s
  have i := release_cost x.launch x.coins (block m)
  have k := Nat.mul_le_mul_left L (block_mass m 0)
  have p := overhead_cost x.history x.coins m
  have u := Nat.mul_le_mul_left (layers N*L) (mass_zero m c)
  have v := Nat.mul_le_mul_right (mass m 0) (Nat.le_mul_of_pos_left L (layers_pos N))
  have z := Nat.le_mul_of_pos_left (mass m c)
    (Nat.mul_pos (layers_pos N) (show 0 < L by have := x.coins;omega))
  unfold ask calls
  unfold block at i j k
  linarith only [j,g,t,i,k,p,u,v,z,Nat.zero_le (mass m c)]

theorem Account.invoice (x : Account q N h C L) (a c : ℕ) :
    full N N a (fee (calls N L) a c) (L*span a c) ≤ Tied.due N (total N L) c a := by
  refine (plane N N a c (calls_ge N L)).trans ?_
  have y := x.coins
  have v : 1 ≤ 10000001*calls N L := by have := calls_ge N L;omega
  have i := Nat.mul_le_mul_left (layers N*((a+1)*N)) v
  change _ ≤ total N L*((a+1)*N+mass a c)
  unfold total
  linarith only [i]

end Rates
end
end FastLDMI.TS2
