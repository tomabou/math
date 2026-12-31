import Rank2.OnlineMeso.Chain
import Rank2.OnlineLocal.Speed

/-! The search stages on a fixed alphabet, starting at any point.
The recovery calls use the separate two-unit warm stage. -/
set_option autoImplicit false
namespace Rank2.OnlineMeso
open Online

theorem overall (h : AllPhases) {ε : ℝ} (hε : 0 < ε) :
    ∃ f c a, Rated f (fun m => 2*m) (fun _ => 0) (599/200+ε) ∧
      Nonempty (BoundedExec f c a) :=
  combine h hε (OnlinePivot.speed hε fun _ hδ =>
    OnlineLocal.quick hδ (fun η hη => (h η hη).2.2.2) (warmHalf h))

end Rank2.OnlineMeso
