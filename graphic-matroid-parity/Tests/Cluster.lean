import GMP.Cluster.Setup

namespace GMP.Cluster.Examples

def sample : Outer.Board := ((5,#[2,1,1,4,0,1,4,2]),#[true,false])
def rows := (Tree.setup sample).1.2
def result := setup (5,rows)
def empty := setup (0,(Tree.setup ((0,#[]),#[])).1.2)

def entries (s : Store) := (List.range (root s).1).map (·+1)

def ancestorTest (s : Store) (i j : ℕ) : Bool :=
  (node s i).first ≤ (node s j).first && (node s j).past ≤ (node s i).past

def allLca (s : Store) : Bool :=
  (entries s).all fun i => (entries s).all fun j =>
    let k := (lca s i j).1
    ancestorTest s k i && ancestorTest s k j &&
      (entries s).all fun p =>
        !(ancestorTest s p i && ancestorTest s p j) || ancestorTest s p k

def allCuts (n : ℕ) (a : Array Tree.Row) (s : Store) : Bool :=
  (List.range a.size).all fun i =>
    let t := Tree.row a i
    !t.1 || (List.range n).all fun u => (List.range n).all fun v =>
      let token (x : ℕ) : Bool := t.2.1 ≤ x && x < t.2.2
      (path s (leaf s i).1 (vertex s u).1 (vertex s v).1).1 == (token u != token v)

#guard (root result.1).1 == 21
#guard (node result.1 21).extent == (1,12)
#guard result.2 ≤ 3400*(5+1)*(Time.width 5+1) + 24*rows.size
#guard allLca result.1
#guard allCuts 5 rows result.1
#guard (root empty.1).1 == 1
#guard (leaf empty.1 0).1 == 1
#guard (lca empty.1 1 1).1 == 1
#guard allLca empty.1

end GMP.Cluster.Examples
