import FastLDMI.Global.Spiral.Prepend

/-! # The fourth staged operation in the actual price update

Rebuild, watch and batch have their own task prefix. For the remaining
operation, following the monadic bind through the whole price write
gives the same result and exactly the extra cost of generating and
passing the controller value. The two semantic metadata fields can be
changed arbitrarily without changing this equation. -/

namespace FastLDMI.Audit.GlobalCharges
open LDMI Global Global.Spiral Pulse
noncomputable section
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 2200

variable {T I W K U : Type}
    (a : Axis T) (r : Runtime T I K W) (δ : T → ℤ)
    (e : Extra T I K) (j : Moved T I K W × Square T I K)

theorem lift_charge (p : Pulse U) (f : U → Rack T I K) (g : Rack T I K)
    (same : g.update = (f p.val).update) :
    let actual := writeLift a r δ (staged p f) e j
    let continuation := writeLift a r δ g e j
    actual.val = continuation.val ∧ actual.time = p.time + 1 + continuation.time := by
  simp only [writeLift,staged,bind_val,bind_time,same,true_and]
  omega

end
end FastLDMI.Audit.GlobalCharges
