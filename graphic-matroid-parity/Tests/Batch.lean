import GMP.Batch

namespace GMP.Batch.Examples

def wedge : Instance (Fin 3) (Fin 1) :=
  ⟨fun (_,b) => if b then (0,1) else (1,2)⟩

-- Force a positive contact in the band stack, independent of the greedy pass.
def trial (cap : ℕ) :=
  fromInput (dense (ZMod 2) 1 3) wedge.matrix 0 cap ∅

#guard (trial 1).out.gains == 1
#guard (trial 2).out.last.sort == [0]
#guard (solve wedge).sort == [0]

end GMP.Batch.Examples
