import FastLDMI.TS2.Rates.Desk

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

def plainE (L m : ℕ) := fee (1000*L) (block m) 0
def plainT (L m : ℕ) := L*span (block m) 0

theorem Account.light_time (x : Account q N h C L) (m : ℕ) :
    Flat.factor (depth N)*(rows m)^2+5+(m+m)*8 ≤ 1000*L*mass m 0 := by
  have r : (rows m)^2 ≤ 256*mass m 0 := by
    apply (Nat.pow_le_pow_left (row_bounds m).2 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (area m _)
  have z := Nat.mul_le_mul x.query r
  have t := Nat.mul_le_mul x.coins (area m 0)
  have b : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  linarith only [t,z,b,Nat.zero_le m]

theorem Account.light (x : Account q N h C L) (a₀ : a ≤ 12*N) (K : Type) [Field K]
    [DecidableEq K] :
    Served q.kernels.menu (K:=K) (fun _ p => Oracle.light p) false N a 0 (1000*L) := by
  intro i p t
  have v := x.strip_limit (t.trans a₀) (rows i) le_rfl K
  have f : i+i ≤ rows i := by unfold rows;omega
  refine ⟨_,?_,Oracle.light_ok (K:=K) (N:=a) v.toGood f le_rfl (row_bounds i).1⟩
  change Flat.factor (depth N)*(rows i)^2+5+
    (Axis.sum (Strip.fin i) (Strip.fin i)).len*8 ≤ _
  simpa only [Axis.length_eq,Fintype.card_sum,Fintype.card_fin] using x.light_time i

theorem Account.ordinary (x : Account q N h C L) (K : Type) [Field K]
    [DecidableEq K] (s : m ≤ N) :
    Budget ((family q.kernels).ordinary K N m) false N (8*m+4) (plainE L m) (plainT L m) := by
  have t : block m ≤ 12*N := by unfold block;have := x.pos;omega
  exact x.ready (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)) t (x.light t K)

end Rates
end
end FastLDMI.TS2
