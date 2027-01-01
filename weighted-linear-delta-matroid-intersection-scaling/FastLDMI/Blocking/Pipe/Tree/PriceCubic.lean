import FastLDMI.Blocking.Pipe.Tree.Fits

/-! The local engine price is cubic in the logarithmic height. The cumulative coefficient is kept in natural arithmetic. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

variable {z : Kit}

theorem cube (a : 0 < e) : e ≤ e^3 := Nat.le_self_pow (by decide) _

theorem expense_bound (a : 0 < e) (h : k+1 ≤ e) : expense k ≤ 200000000000*e^3 := by
  have v : TF.prep (DNS.budget k) k ≤ (7*(10000000000*e)+10+1000000000)*e^2 := by
    unfold TF.prep DNS.budget DNS.rate
    gcongr
  have l := cube a
  have m := Nat.pow_le_pow_right a (by decide : 2 ≤ 3)
  unfold expense engineCost TF.rate DNS.rate
  ring_nf at v ⊢
  omega

theorem volume_bound (a : 0 < e) (h : k+1 ≤ e) (p : C ≤ e) :
    volumePrice C k N ≤ 2000000000000*e^3*(N+1) := by
  have v := expense_bound a h
  have l := cube a
  have y : TF.rate k ≤ 150000000*e := Nat.mul_le_mul_left _ h
  have w : 5*expense k+TF.rate k+202000*C+20000 ≤ 2000000000000*e^3 := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right (N+1) w)
  unfold volumePrice costRate recoveryRate collectRate
  ring_nf;omega

theorem local_prices (a : 0 < e) (h : k+1 ≤ e) (p : C ≤ e) :
    1000*(N+1)^2 + foundation N k + finalRate N C + costByCall N*(5*N) +
      volumePrice C k N*(7*N) ≤ 20000000000000 * (e^3*(N+1)^2) := by
  have v := Nat.mul_le_mul_right ((N+1)^2)
    (show 1000+(expense k+2000)+(1000*C+2000)+2500 ≤ 2000000000000*e^3 by
      have := cube a;have := expense_bound a h;omega)
  have u := Nat.mul_le_mul (volume_bound (N:=N) a h p)
    (show 7*N ≤ 7*(N+1) by omega)
  unfold foundation finalRate costByCall
  ring_nf at v u ⊢
  omega

end Format

end
end FastLDMI.Blocking.Tree
