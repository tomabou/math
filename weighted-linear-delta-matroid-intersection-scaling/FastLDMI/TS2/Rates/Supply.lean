import FastLDMI.TS2.Rates.Profiles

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

def allowance (q : Global.Arithmetic δ) (g : ℕ → ℕ) (n : ℕ) :=
  1000000 + price q n + 4*(price q n+128)*stretch n^2 +
  depth n + Strip.rate (3*price q n) (depth n) + Flat.factor (depth n) +
  Gliding.Epoch.rate q.menu δ (12*n) + g n

theorem allowance_ok (q : Global.Arithmetic δ) {g : ℕ → ℕ} (a : Series g 0) :
    Series (allowance q g) (δ+δ) := by
  have y := price_ok q
  have i := (y.initial 1000000).together (((y.constant 128).factor 4).right (space.logPow 2))
  have j := (i.together (levels.extend y.nonneg)).together (strip q)
  exact ((j.together (packed.extend y.nonneg)).together (launch q)).together (a.extend y.nonneg)

theorem account (q : Global.Arithmetic δ) (g : ℕ → ℕ) (p : 0 < N) :
    Account q N (g N) (price q N) (allowance q g N) := by
  refine ⟨p,fun _ => matrix q p,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold allowance <;> omega

end Growth

/-- The published factory depends only on the finite matrix kernels.
The fee function, including its dependence on the recursive logging rate,
appears exclusively in the cost theorem. -/
theorem supply : Supply := by
  intro ε p g a _
  obtain ⟨r,b,d,e,f,y⟩ := MM.matrix_kernels (show 0 < ε/2 by positivity)
  let q : Global.Arithmetic (ε/2) := ⟨r,b,d,e,f,y⟩
  refine ⟨family q.kernels,fun n => total n (Growth.allowance q g n),?_,?_⟩
  · exact (Growth.billing (Growth.allowance_ok q a)).extend (by linarith)
  intro K _ _ N i c h s
  exact (Growth.account q g h).valid K c s

end Rates
end
end FastLDMI.TS2
