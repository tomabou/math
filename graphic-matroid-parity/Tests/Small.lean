import GMP.Small.Interface

namespace GMP.Small.Examples

/-- A loop, a parallel pair, a nontrivial join, two components. -/
def graph : Edges := #[(0,0),(0,1),(1,0),(2,3),(2,1),(4,5),(0,3)]
def demo := setup (6,graph)
def field : Registers := #[1,1,0,1,1,0,1]
def demand : Registers := #[1,0,0,1,1,1]

#guard demo.1.1 == graph
#guard demo.1.2.1.1 == #[false,true,false,true,true,true,false]
#guard demo.1.2.1.2 == #[1,1,1,1,5,5]
#guard (potential (demo.1.2,field)).1 == ((demo.1.2,field),#[1,0,1,0,0,0])
#guard (flow (demo.1.2,demand)).1 == ((demo.1.2,demand),#[0,1,0,1,1,1,0])
#guard (setup (0,#[])).1.2.1 == (#[],#[])
#guard (potential ((setup (3,#[])).1.2,#[])).1.2 == #[0,0,0]
#guard (flow ((setup (1,#[(0,0)])).1.2,#[0])).1.2 == #[0]
#guard demo.2 ≤ price 6 7
#guard (flow (demo.1.2,demand)).2 ≤ price 6 7
#guard (potential (demo.1.2,field)).2 ≤ price 6 7

#print axioms setup_checked
#print axioms setup_spec
#print axioms potential_checked
#print axioms potential_spec
#print axioms flow_checked
#print axioms flow_spec

end GMP.Small.Examples
