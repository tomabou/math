import GMP.Near.Stage.Phase
import GMP.Near.Vista.Probe
import GMP.Tiered.Setup

namespace GMP.Near.Vista.Examples

open GMP.Queries.Digit

def zero : Radix.Key := (0,0,0,0)
def base : Radix.Key := (0,2,2,2)
def ask : Radix.Key := (1,0,0,0)
def lower : Side := (true,1,base,zero)
def higher : Side := (true,2,ask,zero)
def disabled : Side := (false,1,ask,zero)
def stale : Side := (false,1,base,zero)

-- The scalar parity bit is one, but repeated contacts cancel.
#guard Filter.raw (base,false,ask,zero)
#guard test (lower,higher,disabled)
#guard !test (lower,higher,higher)
#guard !test (lower,disabled,disabled)

-- The two exceptional cases accept provisionally even at zero parity.
#guard test (stale,higher,higher)
#guard test (lower,(true,1,ask,zero),(true,1,ask,zero))
#guard !test ((true,0,base,zero),(true,0,ask,zero),(true,0,ask,zero))

-- All strict comparisons, including the four tests of shell numbers.
def passed (v : Side) := (List.range channels).filter fun j =>
  decide (axis (v,j) < cut ((higher,disabled),j))
#guard passed lower == [0,32,33,34,35,64,96,97,98,99,129,130,132]
#guard passed stale == [0,32,33,34,35,64,96,97,98,99,128,129,130,132]

-- Both orientation builds have the same cap and preserve the origin.
def seed : GMP.Tiered.Input :=
  (((17,#[]),#[]),default,default,(2,3),(17,#[],#[(1,2),(3,4)]),#[])
def stage := (GMP.Tiered.prepare seed).1
def right (x : GMP.Tiered.Package) :=
  x.1 == 384 && x.2.1.1.1 == 17 && x.2.1.1.2.1 == 4 &&
    x.2.2.2 == (2,5^20)
#guard right stage.1.1 && right stage.1.2
#guard stage.2.2.1.2.2 == #[(1,2),(3,4)]

#print axioms Aligned.same
#print axioms Inputs.tariff
#print axioms Tariff.coordinates
#print axioms physical
#print axioms Tariff.probe
#print axioms Tier.supported
#print axioms Stage.phases
#print axioms GMP.Panels.FrozenChart.EntryList.prepare
#print axioms GMP.Tiered.prepare_checked
#print axioms GMP.Tiered.prepare_spec

end GMP.Near.Vista.Examples
