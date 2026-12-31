import Rank2.Eliminate.Sentence
import Rank2.Eliminate.Ground
import Rank2.Eliminate.Lift

/-! A total field decision procedure. The executable definition depends
on neither a compactness argument nor a search for formal derivations. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

def valid (zeroOnly : Bool) (p : Fml) : Bool :=
  ground zeroOnly (.not (close (arity p) p.not))

theorem valid_iff (z : Bool) (p : Fml) :
    valid z p = true ↔
      ∀ (K : Type) [Field K] [DecidableEq K] (x : ℕ → K),
        (z = true → CharZero K) → p.holds x := by
  rw [valid,ground_iff,← lift_iff]
  constructor
  · intro h K _ _ _ hz
    exact (sentence p).mp (h K hz)
  · intro h K _ _ _ hz
    exact (sentence p).mpr (h K hz)

end Rank2.Synth.Eliminate
