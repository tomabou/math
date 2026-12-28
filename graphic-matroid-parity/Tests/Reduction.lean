import GMP.Reduction.Array

namespace GMP.Reduction.ArrayCode.Examples

/-- Labels 0 and 3 coincide up to reversing and swapping their edges.
Label 1 contains a loop, label 4 has parallel edges. -/
def mixed : Input := (9,#[6,3,3,2, 0,0,3,7, 8,2,6,8, 2,3,3,6, 5,7,7,5])

#guard (compress mixed).1.2 == (4,#[2,1,1,0, 3,0,2,3])
#guard (compress mixed).1.1.toList.take 2 == [0,2]
#guard (compress mixed).2 ≤ 106 + 65*9 + 605*5
#guard (wrap (fun _ => Cost.ret #[0,1]) mixed).1 == #[0,0,1,0,0]
#guard (exportBits #[0,1,0]).1 == #[false,true,false]
#guard (importBits #[true,false,true]).1 == #[1,0,1]

def trivial : Input := (4,#[1,2,2,1, 2,2,0,1])

#guard (compress trivial).1.2 == (0,#[])
#guard (wrap (fun _ => Cost.ret #[1,1]) trivial).1 == #[0,0]
#guard (compress (0,#[])).1 == (#[],0,#[])
#guard (wrap (fun _ => Cost.ret #[1,1]) (0,#[])).1.isEmpty

end GMP.Reduction.ArrayCode.Examples
