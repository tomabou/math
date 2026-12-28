import GMP.Queries.Anchor.Rest
import GMP.Queries.Anchor.Ask
import GMP.Queries.Anchor.Pass
import GMP.Queries.Anchor.Cut

namespace GMP.Queries.Anchor.Examples

open GMP.Cost Keys

def test : Anchor.Test 1 1 ℕ ℕ :=
  (Choice.walk 1 Keys.smaller).nz.reindex (fun x => (x.1.1.2,x.2.1.2)) id

def cfg : Bridge.Config := ⟨4,6,6,6⟩
def fresh := (reserve 0 1 1 test cfg.sizes).1

def axis (i j k l : ℕ) : Tuple 2 := ((i,j),k,l)

def init : Entries ℕ 1 :=
  #[(0,(0,4),axis 1 2 3 4), (1,(0,2),axis 1 2 3 5), (3,(1,1),axis 1 3 5 7)]
def past := (Ordered.build ((1,6),#[(5,0)])).1
def ready := (wake 0 1 1 test (((3,6),(8,1,1),past,init),fresh)).1
def sizes (s : Local 1 1 ℕ) := (s.2.1.1.1,s.2.2.2.1.1)
def nameAt (s : Local 1 1 ℕ) (i : ℕ) := (Pool.fetch (0,0,defaultRow 0 1) (s.2.1,i)).1.2
def trim (s : Local 1 1 ℕ) (c q : ℕ) := (Anchor.cut 0 1 1 test Pool.change (s,c,q)).1

-- Old comparison at 5, with coincident first endpoints. Fresh cuts
-- are by channel and repeated scans are allowed.
#guard Ordered.count ready.1.2.1 == 12
#guard digit ready.1.2 8 1 0 4 < digit ready.1.2 8 1 0 5
#guard (nameAt ready 0).1 == (nameAt ready 1).1
#guard (nameAt ready 0).2.1 != (nameAt ready 1).2.1
#guard sizes ready == (3,3)
def cut1 := trim ready 1 3
#guard sizes cut1 == (2,3)
#guard sizes (trim cut1 1 3) == (2,3)
def cut2 := trim cut1 0 3
#guard sizes cut2 == (0,3)
#guard (Pool.fetch (0,0) (cut2.2.2.2,7)).1 == (true,1,1)
#guard (Pool.fetch (0,0) (cut2.2.2.2,1)).1 == (true,0,4)
#guard (Pool.fetch (0,0) (cut2.2.2.2,3)).1 == (true,0,2)

#print axioms Idle.wake
#print axioms Active.ask
#print axioms Active.cut
#print axioms Active.pass
#print axioms Active.retire
#print axioms Sized.linear
#print axioms scale_debit

end GMP.Queries.Anchor.Examples
