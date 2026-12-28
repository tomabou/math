import GMP.Shell.Close

namespace GMP.Shell.Close.Examples

open GMP.Panels.Commit

private def gates : Array Gate := #[(1,2,0),(4,3,0),(5,4,4)]

private def raw : Array Position :=
  #[Position.blank,(1,1,true,false,false,4),(2,1,false,true,false,5),
    (2,1,false,true,false,6),(1,4,false,false,false,3)]

private def ledger : Ledger :=
  #[vacant,(2,6,true),vacant,vacant,(0,4,false)]

#guard (build (raw,ledger)).1 == #[(0,0),(6,4),(0,0),(0,0),(0,0)]
#guard (run ((raw,ledger),gates,#[false,true,false])).1 == #[false,true,true]
#guard (run ((raw,ledger),gates,#[false,true,false])).2 ≤ 26+14*3+32*3+32*5
#guard (run ((#[],#[]),#[],#[])).1 == #[]

end GMP.Shell.Close.Examples
