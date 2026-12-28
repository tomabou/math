import GMP.Queries.Bridge.Through

namespace GMP.Queries.Bridge.Examples

open GMP.Cost GMP.Queries.Keys

def test : Test 1 ℕ ℕ ℕ :=
  (Choice.walk 1 Keys.smaller).nz.reindex (fun x => (x.1.2,x.2.2)) id

def cfg : Config := ⟨3,2,2,2⟩
def fresh : Ready 1 ℕ ℕ := (prepare 1 test (0,0) cfg.sizes).1
def get (p : Array (Edge ℕ ℕ) × ℕ) := Cost.read p.1 p.2 (0,0,0,0,0)
def initial : Array (Edge ℕ ℕ) := #[(0,0,1,0,0),(1,0,1,3,3)]
def boot := stock 1 test (0,0) get ((2,initial),fresh)
def active : Ready 1 ℕ ℕ := boot.1.2
def shift (s : Ready 1 ℕ ℕ) (i : ℕ) := (evacuate 1 test (0,0) Pool.change (s,i)).1
def run (s : Ready 1 ℕ ℕ) (flag : Bool) (i x : ℕ) :=
  (route 1 test (0,0) Pool.change (s,flag,i,x)).1
def readTrue : Net.Reader ℕ ℕ :=
  fun s => frame (fun z : ℕ × ℕ => Cost.lt z.1 z.2) (s.1,s.2,s.1)
def find (s : Ready 1 ℕ ℕ) (i : ℕ) := answer 1 test (0,0) readTrue ((s.2.1,i),i)
def sizes (s : Ready 1 ℕ ℕ) := (s.1.1.1,s.2.2.1.1)

#guard sizes active == (2,1)
#guard (find active 2).1.2 == (true,0)
#guard (find active 0).1.2.1 == false
#guard (Pool.fetch 0 (active.2.2,4)).1 == (true,3)

-- Removing the newest edge silences the walk, moves its marking
-- to the other edge, and forwards the removed edge as a bypass.
def cut := shift active 1
#guard sizes cut == (1,2)
#guard sizes (shift cut 1) == (1,2)
#guard (find cut 2).1.2.1 == false
#guard (Pool.fetch 0 (cut.2.2,0)).1 == (true,0)
#guard (Pool.fetch 0 (cut.2.2,3)).1 == (true,3)
#guard (Pool.fetch 0 (cut.2.2,4)).1.1 == false

-- Delete one graph row and a bypass row. Reuse both slots with
-- new values in the same interval. Then close and reopen.
def gone := run (run cut false 0 0) false 1 3
#guard sizes gone == (0,0)
def reused := run (run gone true 0 1) true 1 2
#guard sizes reused == (0,2)
def src := (Pool.change ((Pool.change ((Pool.init 0 3).1,true,0,1)).1,true,1,2)).1
def reset := close 1 test (0,0) (src,reused)
#guard sizes reset.1.2 == (0,0)
#guard sizes (stock 1 test (0,0) get ((2,initial),reset.1.2)).1.2 == (2,1)

#print axioms prepare_spec
#print axioms stock_spec
#print axioms route_spec
#print axioms evacuate_spec
#print axioms Live.through
#print axioms Live.seek
#print axioms close_spec

end GMP.Queries.Bridge.Examples
