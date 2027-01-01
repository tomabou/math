import FastLDMI.TS2.Rates.Ask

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

theorem Account.valid (x : Account q N h C L) (K : Type) [Field K] [DecidableEq K]
    (c : ℕ) (s : a ≤ N) :
    (family q.kernels).Valid K N a h c (total N L) := by
  refine ⟨δ,q.menu,plainE L,plainT L,q.fleet,?_,?_⟩
  · intro m _ d
    exact x.ordinary K (d.trans s)
  intro t y
  have z : Served q.kernels.menu (fun i _ => t i) true N a c (calls N L) := by
    intro m b l
    exact ⟨_,x.ask_ok K c (l.trans s),y m b l⟩
  exact ⟨_,_,x.ready (calls_ge N L) (by omega) z,x.invoice a c⟩

end Rates
end
end FastLDMI.TS2
