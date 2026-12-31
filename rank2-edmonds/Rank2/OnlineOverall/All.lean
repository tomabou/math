import Rank2.OnlineOverall.Range
import Rank2.OnlineOverall.Low
import Rank2.OnlineAssets.All
import Rank2.OnlineMeso.Overall

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

/-- Fix the hardware and all operation budgets once for each precision.
The integer dimensions and the current numerical target are runtime inputs.
The same stock serves the two intermediate bands, the finishing calls and
stationary local restrictions. -/
theorem all (h : OnlinePhase.Certified) : OnlineMeso.AllPhases := by
  intro ε hε
  obtain ⟨η,_,hη,ha,hs,hm,hh⟩ := OnlineAssets.all_assets hε
  obtain ⟨_,_,_,_,_,_,r,he⟩ := available h ha
  rw [← he] at hη hs hm hh
  obtain ⟨hs,hf⟩ := low h r hη hs
  exact ⟨hs,mid OnlineSchedule.tall h r hη hh,
    mid OnlineSchedule.mid h r hη hm,hf⟩

end Rank2.OnlineOverall
