import GMP.Batch
import GMP.Greedy
import GMP.Solver.Input
import GMP.Reduction.Array

/-!
# Executable small examples for the paper

Run `lake env lean --run examples/Paper.lean`, or supply a vertex count
followed by groups of four endpoints, all zero-based. The reference
solver uses the full numerical tables and has a proof of optimality.
Only the separately reported compression and greedy routines use the
event-cost language here. The faster theorem is `GMP.main`.
-/

namespace PaperExamples

open GMP

def solve (n : ℕ) (a : Array ℕ) : Option (Array Bool) :=
  if h : Endpoints.Valid n (a.size / 4) a
  then some (mask (Batch.solve (Endpoints.graph h)))
  else none

theorem solve_spec {n : ℕ} {a : Array ℕ} (h : Endpoints.Valid n (a.size / 4) a) :
    ∃ z, solve n a = some z ∧ z.size = a.size / 4 ∧
      (Endpoints.graph h).Maximum (decode (a.size / 4) z) := by
  rw [solve,dite_eq_left h]
  exact ⟨_,rfl,size_mask _,by rw [decode_mask]; exact Batch.maximum _⟩

def selected (a : Array Bool) : List ℕ :=
  (List.range a.size).filter fun i => a[i]?.getD false

def display (n : ℕ) (a : Array ℕ) : IO UInt32 := do
  let some result := solve n a | do
    IO.eprintln "Expected four in-range endpoints per pair, numbered from zero."
    return 1
  let greedy := Greedy.run (n,a)
  let compressed := Reduction.ArrayCode.compress (n,a)
  IO.println s!"{n} vertices, {a.size / 4} pairs"
  IO.println s!"  Endpoints {a}"
  IO.println s!"  Greedy selection {selected greedy.1}"
  IO.println s!"  Optimal mask {result}"
  IO.println s!"  Optimal selection {selected result}"
  IO.println s!"  Charged operations, original-order greedy pass {greedy.2}"
  IO.println s!"  Charged operations, compression alone {compressed.2}"
  return 0

def examples : IO UInt32 := do
  IO.println "Two paths whose union is a four-cycle (Figure 1)"
  let rc ← display 4 #[0,1,1,2, 2,3,3,0]
  if rc != 0 then return rc
  IO.println "\nA length-three augmentation"
  let rc ← display 5 #[0,1,2,3, 0,1,1,2, 2,3,3,4]
  if rc != 0 then return rc
  IO.println "\nA loop, a reversed duplicate, parallel edges and isolated vertices"
  display 9 #[6,3,3,2, 0,0,3,7, 8,2,6,8, 2,3,3,6, 5,7,7,5]

end PaperExamples

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then return ← PaperExamples.examples
  let some (n :: a) := args.mapM String.toNat? | do
    IO.eprintln "Use nonnegative integers. Give the vertex count first."
    return 1
  PaperExamples.display n a.toArray

