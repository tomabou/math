import FastLDMI.Blocking.Pipe.Tier.LiteOnline
import FastLDMI.Blocking.Pipe.Tier.CircuitDirect
import FastLDMI.Blocking.Pipe.Tier.ChordMain

/-! Instantiation with the direct circuit parser and the backward color pass.
The online theorem identifies the actual interleaving with the numeric charge of the enclosing period. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}


def physicalReader : Reader := directService directBuilder decoder

theorem physicalReader_ok : Available physicalReader :=
  direct_supply direct_builds decoder_restores

theorem physicalReader_online {p : Result (Solution d D K)}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}
    (f : physicalReader.run z y p) (ok : s.Valid n) (e : s.value = z.raw)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y) :
    Online directBuilder decoder z y s h short a p (Numeric.rounds s p.value.request) :=
  Direct.online f ok e h short a

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

