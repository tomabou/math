import FastLDMI.Audit.CellOrigin.Copies
import FastLDMI.Audit.CellOrigin.Trace

/-!
# An immutable source, a writable sweep and the final readout
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Isolated

def privateRun (v : Axis V) (A : Matrix V V K)
    (F : Matrix V V K → Pulse (Matrix V V K))
    (G : Matrix V V K → Pulse (Stripe V K)) : Trace (Store V K × Matrix V V K) := do
  let temp ← scalar (copy v A)
  let t ← paid (F temp)
  let z ← paid (G t)
  let Z ← scalar (paint v t z)
  paid (Pulse.join Z A)

theorem private_fits (v : Axis V) (A : Matrix V V K) (size : 4 ≤ v.len)
    (F : Matrix V V K → Pulse (Matrix V V K))
    (G : Matrix V V K → Pulse (Stripe V K)) :
    Fits (privateRun v A F G) (do
      let t ← F A
      let Z ← (do
        let z ← G t
        Replay.Code.render v z t)
      Pulse.join Z A) := by
  have b := two_writes v size A (F A).val (G (F A).val).val
  have e := (paint_exact v (F A).val (G (F A).val).val).1
  simp only [Fits,privateRun,next_time,next_val,paid_val,paid_time,scalar_val,scalar_time,
    Pulse.bind_time,Pulse.bind_val,(copy_exact v A).1,e,Pulse.join]
  exact ⟨trivial,by omega⟩

end Isolated

end
end FastLDMI.Audit.CellOrigin
