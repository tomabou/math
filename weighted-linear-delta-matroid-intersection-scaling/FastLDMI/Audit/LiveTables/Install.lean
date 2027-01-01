import FastLDMI.Audit.LiveTables.Search
import FastLDMI.Audit.LiveTables.Panels
import FastLDMI.Audit.LiveTables.Choices
import FastLDMI.Execution.Tables.Install

/-! Installation of the simultaneous interpreters on exactly the compiled parameters. -/

namespace FastLDMI.Audit.LiveTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open MM.Schur (Rect Sq)
open Coefficients (fee)
noncomputable section

structure Installed (x : Global.Concrete.Parameters) : Prop extends CheckedTables.Installed x where
  liveBase : Family x.kernels
  liveGrid : ∃ δ : ℝ, 0 < δ ∧ ∃ f, Series f δ ∧ ∀ N, Grid x.menu N (f N)
  liveOrdinary : Search x.ordinary
  liveTied : Family x.tied

theorem installed {x : Global.Concrete.Parameters} (h : CheckedTables.Installed x) :
    Installed x := by
  obtain ⟨δ,e,f,t,q⟩ := h.grid
  exact ⟨h,family h.base,⟨δ,e,f,t,fun N => grid_ok (q N)⟩,search h.ordinary,family h.tied⟩

theorem installed_iff {x : Global.Concrete.Parameters} :
    Installed x ↔ CheckedTables.Installed x := ⟨Installed.toInstalled,installed⟩

end
end FastLDMI.Audit.LiveTables
