import Rank2.OnlineInner.Supplement
import Rank2.Forest.ExposureGeneric

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


/-- Uniform decision and witness construction inside a connected component.
The same alphabet bound applies at all descendant sizes. -/
theorem ready {ε : ℝ} (hε : 0 < ε) (h : OnlineExposure.Ready ε) :
    Ready ε := by
  have ht : Docket.Theory := ⟨Expose.reveal,Expose.preserve,Expose.generic⟩
  apply from_atoms hε
  · exact supported ht hε (skip_rate (s:=9/4+ε) (by linarith)) skipEC
  obtain ⟨F,c,a,hF,⟨e⟩⟩ := h
  obtain ⟨S,hp,hf⟩ := Rotation.focused hε
  obtain ⟨T,hT⟩ := Packets.irregular ht.reveal hε hp hf hF
  have r := Packets.solveRun S T (Guard.wrap F) (c:=c) (a:=a)
    (by rw [Guard.spec_wrap];exact e)
  rw [Guard.spec_wrap] at r
  exact supported ht hε hT r

end Rank2.OnlineInner
