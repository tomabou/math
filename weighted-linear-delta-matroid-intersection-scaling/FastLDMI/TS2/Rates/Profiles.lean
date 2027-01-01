import FastLDMI.TS2.Rates.MatrixPrice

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

namespace Growth

theorem levels : Series depth 0 := Series.logLimit

theorem logs : Series (fun n => DNS.rate (depth n)) 0 :=
  (levels.constant 1).factor 10000000000

theorem packed : Series (fun n => Flat.factor (depth n)) 0 := by
  have i : Series (fun n => DNS.budget (depth n)) 0 := (logs.factor 7).constant 10
  have j : Series (fun n => TF.prep (DNS.budget (depth n)) (depth n)) 0 :=
    (i.constant 1000000000).left ((levels.constant 1).logPow 2)
  have k : Series (fun n => TF.rate (depth n)) 0 := (levels.constant 1).factor 150000000
  have l : Series (fun n => Flat.rate (depth n)) 0 := (j.together k).constant 150
  exact (l.right (Series.fixed 4)).initial 180000

theorem strip (q : Global.Arithmetic δ) :
    Series (fun n => Strip.rate (3*price q n) (depth n)) (δ+δ) := by
  have y := price_ok q
  have c := (((y.factor 3).factor 2).initial 2000).together ((logs.factor 7).extend y.nonneg)
  exact (c.right (levels.constant 1)).initial 400

theorem space : Series stretch 0 := (levels.constant 1).factor 1024
theorem phases : Series layers 0 := ((levels.constant 1).logPow 2).factor 100000000

theorem billing {g : ℕ → ℕ} (a : Series g ε) : Series (fun n => total n (g n)) ε :=
  (phases.factor 10000001).left ((phases.factor 10000000000000000).left a)

end Growth

end Rates
end
end FastLDMI.TS2
