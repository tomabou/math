import FastLDMI.Audit.CellOrigin.Trigger
import FastLDMI.Reframe.Launch

/-!
# The actual labels sent to high replay trigger writes
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Trigger

variable [Fintype V] [DecidableEq K]

theorem packet (v : Axis V) {s : Fin k → Event V K} {P Q : Arbor.Input V K} {D : Finset V}
    {w : Unroll.Path P D s} {p : Prefer.Packet V K k} (h : Prefer.Ready w Q p)
    (pos : 0 < k) (len : k ≤ v.len) (A : Matrix V V K) :
    Active v p.labels A := by
  obtain ⟨π,N,c,e,_⟩ := h
  rw [e]
  exact active v (s:=Fold.labels s p.actions π) (fun i => (c.action i).hub) pos len A

end Trigger

end
end FastLDMI.Audit.CellOrigin
