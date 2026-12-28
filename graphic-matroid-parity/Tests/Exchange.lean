import GMP.Batch
import GMP.Greedy
import GMP.Solver.Input

/-!
The greedy pass can stop at one pair even when two are attainable.
The executable dense reference solver certifies the exchange independently
of the existence theorem for the faster procedure.
-/

namespace GMP.Examples

def positions : Array ℕ := #[0,1,2,3, 0,1,1,2, 2,3,3,4]

def graph := Endpoints.graph (by decide : Endpoints.Valid 5 3 positions)

example : encode graph = (5,positions) := Endpoints.roundtrip _
example : graph.Maximum (Batch.solve graph) := Batch.maximum graph

#guard Greedy.run (5,positions) == (#[true,false,false],378)
#guard mask (Batch.solve graph) == #[false,true,true]

/-- Each pair alone is a forest. Their union is a four-cycle. -/
def square := Endpoints.graph (by decide :
  Endpoints.Valid 4 2 #[0,1,1,2, 2,3,3,0])

#guard mask (Batch.solve square) == #[true,false]

#guard decide (Endpoints.Valid 0 0 #[])
#guard !decide (Endpoints.Valid 0 1 #[0,0,0,0])
#guard !decide (Endpoints.Valid 4 1 #[1,2,3,4])
#guard !decide (Endpoints.Valid 4 1 #[0,1,2])
#guard !decide (Endpoints.Valid 4 1 #[0,1,2,3,1])
#guard mask (Batch.solve (Endpoints.graph (by decide : Endpoints.Valid 0 0 #[]))) == #[]

#print axioms Endpoints.raw_iff
#print axioms Endpoints.represented

end GMP.Examples
