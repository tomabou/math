import GMP.Screen.Verify

/-!
# Execute an initial branch of the uniform solver

Run `lake env lean --run examples/Screen.lean` or give a vertex count
followed by groups of four endpoints. In file mode use `--batch path`.
Prepend `--events` to include the entire scalar event sequence.
Each valid line produces the mask, status, total cost and the nine
event counts in declaration order. A dash represents the empty mask.
A status of "optimal" covers the entire computation. "continue" covers
only the prefix through the final guard. It makes no optimality claim.
-/

namespace PrefixExamples

open GMP GMP.Execution

def bits (a : Array Bool) : String :=
  if a.isEmpty then "-" else String.ofList (a.toList.map fun b => if b then '1' else '0')

def classes : List Event :=
  [.arithmetic,.compare,.field,.zeroTest,.logic,.load,.store,.assign,.guard]

def letter : Event → Char
  | .arithmetic => 'A'
  | .compare => 'C'
  | .field => 'F'
  | .zeroTest => 'Z'
  | .logic => 'B'
  | .load => 'L'
  | .store => 'S'
  | .assign => 'X'
  | .guard => 'G'

def report (events : Bool) (n : ℕ) (a : Array ℕ) : Option String :=
  if Endpoints.Valid n (a.size/4) a then
    let z := Screen.front.eval (n,a)
    let mask := bits z.1.1.2
    let status := if z.1.2 then "optimal" else "continue"
    let es := z.2 ++ [.assign,.guard]
    let counts := String.intercalate " " (classes.map fun e => toString (es.count e))
    let tail := if events then " " ++ String.ofList (es.map letter) else ""
    some s!"{mask} {status} {es.length} {counts}{tail}"
  else none

def sample (events : Bool) (args : List String) : Option String := do
  let n :: a ← args.mapM String.toNat? | none
  report events n a.toArray

def casesToTry : List (ℕ × Array ℕ) :=
  [(0,#[]),
   (5,#[0,1,2,3, 0,1,1,2, 2,3,3,4]),
   (9,#[0,2,0,3, 0,6,0,7, 0,1,0,2, 0,3,0,4, 0,5,0,6, 0,7,0,8]),
   (9,#[0,4,0,2, 3,7,8,7, 1,3,5,7, 4,5,6,7, 0,1,2,3]),
   (5,#[0,1,1,2, 0,1,1,2]),
   (19,#[0,1,0,2, 0,3,0,4, 0,7,0,6,
       0,9,0,10, 0,11,0,12, 0,13,0,14,
       6,5,1,9, 6,5,0,2, 0,5,0,3,
       0,4,0,1, 5,8,0,7, 0,10,0,11,
       0,12,0,13, 15,16,0,14, 17,18,0,9]),
   (19,#[17,18,0,9, 15,16,0,14, 0,12,0,13,
       0,10,0,11, 5,8,0,7, 0,4,0,1,
       0,5,0,3, 6,5,0,2, 6,5,1,9,
       0,13,0,14, 0,11,0,12, 0,9,0,10,
       0,7,0,6, 0,3,0,4, 0,1,0,2])]

end PrefixExamples

open PrefixExamples

def main (args : List String) : IO UInt32 := do
  let (events,args) := match args with
    | "--events" :: rest => (true,rest)
    | _ => (false,args)
  if args.isEmpty then
    let header := "mask status events arithmetic compare field zeroTest logic load store assign guard"
    IO.println (if events then header ++ " sequence" else header)
    for (n,a) in casesToTry do
      IO.println ((report events n a).getD "invalid")
    return 0
  if let ["--batch",path] := args then
    for row in ← IO.FS.lines path do
      IO.println ((sample events (row.splitOn " ")).getD "invalid")
    return 0
  let some line := sample events args | do
    IO.eprintln "Supply a vertex count followed by four in-range endpoints per pair."
    return 1
  IO.println line
  return 0
