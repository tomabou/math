import GMP.Batch
import GMP.Greedy
import GMP.Solver.Input
import GMP.Reduction.Array

/-!
# File interface for independent small-instance tests

Use one Lean invocation for a list of instances. Each line begins with
the vertex count, followed by one group of four endpoints per pair.
Output one line per instance. The two masks and two counters are followed
by the active vertex count, representative labels and compressed endpoints.
The optimum mask uses the dense implementation of Batch.maximum.
The counters measure just the original greedy pass and the compression.
-/

namespace Reference
open GMP

def bits (a : Array Bool) : String :=
  if a.isEmpty then "-" else String.ofList (a.toList.map fun b => if b then '1' else '0')

def numbers (a : Array ℕ) : String :=
  if a.isEmpty then "-" else String.intercalate "," (a.toList.map toString)

def evaluate (n : ℕ) (a : Array ℕ) : Option String :=
  if h : Endpoints.Valid n (a.size/4) a then
    let opt := mask (Batch.solve (Endpoints.graph h))
    let start := Greedy.run (n,a)
    let prep := Reduction.ArrayCode.compress (n,a)
    let k := prep.1.2.2.size/4
    let labels := numbers (prep.1.1.extract 0 k)
    let a' := prep.1.2.2
    some s!"{bits opt} {bits start.1} {start.2} {prep.2} {prep.1.2.1} {labels} {numbers a'}"
  else none

def sample (s : String) : Option String := do
  let n :: values ← (s.splitOn " ").mapM String.toNat? | none
  evaluate n values.toArray

end Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "Supply an instance file."
    return 1
  let mut count := 0
  for line in ← IO.FS.lines path do
    IO.println ((Reference.sample line).getD "invalid")
    count := count + 1
    if count % 1000 = 0 then IO.eprintln s!"Processed {count} inputs."
  return 0

