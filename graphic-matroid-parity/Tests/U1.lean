import GMP.Time.Search

/-!
Small runs of the checked primitives used by the ordered search.
For the local table we use two slots so that exhaustive tests
can run independently of the asymptotic parameter choice.
-/
namespace GMP.Search.U1.Examples

def table := Mini.prepare 2

-- A prepared table has 16 choices per argument and nine stored relations.
#guard table.1.1 == (2,16)
#guard table.1.2.size == 256
#guard (Mini.diag table.1).1 == 9
#guard (Mini.strict table.1).1 == 2
#guard (Mini.step table.1).1 == 2
#guard (Mini.unit (table.1,1,0)).1 == 4
#guard (Mini.unit (table.1,2,1)).1 == 0
#guard (Mini.pick (table.1,0)).1.1 == false
#guard (Mini.pick (table.1,4)).1 == (true,1,0)

def cell (a i j : ℕ) := a.testBit (2*i+j)

def testTable (a b : ℕ) : Bool :=
  let x := table.1
  let p := Mini.times (x,a,b)
  let q := Mini.both (x,a,b)
  let r := Mini.either (x,a,b)
  let s := Mini.exclude (x,a,b)
  let u := Mini.reverse (x,a)
  (List.range 2).all fun i => (List.range 2).all fun j =>
    (cell p.1 i j == ((cell a i 0 && cell b 0 j) || (cell a i 1 && cell b 1 j))) &&
    (cell q.1 i j == (cell a i j && cell b i j)) &&
    (cell r.1 i j == (cell a i j || cell b i j)) &&
    (cell s.1 i j == (cell a i j && !cell b i j)) &&
    (cell u.1 i j == cell a j i) && p.2 == q.2 && q.2 > 0

#guard (List.range 16).all fun i => (List.range 16).all fun j => testTable i j

-- Predecessors inside and between buckets, with a repeated key and a zero payload.
def initial := VEB.seed (3,11)
def inserted := VEB.put (initial.1,50,4)
def front := VEB.put (inserted.1,17,7)
def changed := VEB.put (front.1,50,0)
def last := VEB.put (changed.1,255,13)

#guard (VEB.get (last.1,16)).1.2 == (1,11)
#guard (VEB.get (last.1,17)).1.2 == (17,7)
#guard (VEB.get (last.1,49)).1.2 == (17,7)
#guard (VEB.get (last.1,50)).1.2 == (50,0)
#guard (VEB.get (last.1,214)).1.2 == (50,0)
#guard (VEB.get (last.1,255)).1.2 == (255,13)
#guard last.2 ≤ 180 + 369*3
#guard (VEB.get (last.1,214)).2 ≤ 91 + 151*3

-- High keys are sorted stably, including repeated reservations.
def keys := #[17,3,0,17,234567,1,65,9,0,4,65]
def sorted := #[0,0,1,3,4,9,17,17,65,65,234567]

#guard (Radix.sort (2,keys)).1 == sorted
#guard (Radix.sort (5,keys)).1 == sorted
#guard (Tournament.sort keys).1 == sorted
#guard (Tournament.sort keys).2 ≤ Tournament.cost keys.size
#guard (Tournament.sort #[]).1 == #[]

#print axioms correct
#print axioms Mini.prepare_checked
#print axioms VEB.put_spec
#print axioms VEB.get_spec
#print axioms Radix.sort_spec
#print axioms Tournament.sort_spec

end GMP.Search.U1.Examples

