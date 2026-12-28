import GMP.Shell.Decode

namespace GMP.Shell.Tape.Examples

def gates : Array Gate := #[(1,2,0),(4,3,0),(5,4,4)]

-- The first gate cancels between the two seeds. The last gate refers to it twice.
#guard (decode ((gates,#[(4,0),(6,0)]),#[false,true,false])).1 == #[false,true,true]
#guard (decode ((gates,#[(6,6)]),#[true,false,false])).1 == #[true,false,false]
#guard (decode ((#[],#[(0,0)]),#[])).1 == #[]
#guard (decode ((gates,#[(6,0)]),#[false,false,false])).2 ≤ 20+14*3+32*3+15

end GMP.Shell.Tape.Examples
