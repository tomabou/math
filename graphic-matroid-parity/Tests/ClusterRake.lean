import GMP.Cluster.Rake.Result

namespace GMP.Cluster.Rake.Examples

def sample : Outer.Board := ((5,#[2,1,1,4,0,1,4,2]),#[true,false])
def rows := (Tree.setup sample).1.2
def active := build (5,rows)
def empty := build (0,(Tree.setup ((0,#[]),#[])).1.2)

#guard active.1.2.1.1 == 21
#guard (draft active.1.2 21).2.2.1 == 11
#guard (draft active.1.2 21).2.2.2 == (0,0)
#guard active.2 ≤ 1500*(5+1)*(Time.width 5+1) + 6*rows.size
#guard empty.1.2.1.1 == 1
#guard draft empty.1.2 1 == (0,0,1,0,0)

end GMP.Cluster.Rake.Examples
