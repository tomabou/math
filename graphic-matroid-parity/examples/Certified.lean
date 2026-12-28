import GMP.Shortcut.Full
import GMP.Shortcut.Readout

/-!
# Run every available stopping test

Eight is a fixed cutoff for the final exhaustive test. The three
earlier tests accept inputs of any size. Output gives the actual mask
on success, the status, total event count and the length of each test's
trace in order. A dash means no mask, or the empty mask on an empty
graph. Prepend --events to request the chronological event sequence.
-/

namespace CertifiedExamples

open GMP GMP.Execution

def bits (a : Array Bool) : String :=
  if a.isEmpty then "-" else String.ofList (a.toList.map fun b => if b then '1' else '0')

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
    let r := Shortcut.inspect (Shortcut.tests 8) (n,a)
    let result := match r.answer with
      | .inl mask => bits mask ++ " optimal"
      | .inr _ => "- continue"
    let lengths := r.parts.map List.length
    let counts := String.intercalate "+" (lengths.map toString)
    let tail := if events then " " ++ String.ofList (r.parts.flatten.map letter) else ""
    some s!"{result} {lengths.sum} {counts}{tail}"
  else none

def sample (events : Bool) (args : List String) : Option String := do
  let n :: a ← args.mapM String.toNat? | none
  report events n a.toArray

def example19 : Array ℕ :=
  #[0,1,0,2, 0,3,0,4, 0,7,0,6, 0,9,0,10, 0,11,0,12,
    0,13,0,14, 6,5,1,9, 6,5,0,2, 0,5,0,3, 0,4,0,1,
    5,8,0,7, 0,10,0,11, 0,12,0,13, 15,16,0,14, 17,18,0,9]

def reverse19 : Array ℕ := Id.run do
  let mut a := #[]
  for i in [0:15] do
    for j in [0:4] do
      a := a.push example19[4*(14-i)+j]!
  return a

def four : Array ℕ := #[0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4]

def fixtures : List (ℕ × Array ℕ) :=
  [(0,#[]),
   (5,#[0,1,2,3, 0,1,1,2, 2,3,3,4]),
   (19,example19),
   (19,reverse19),
   (5,four),
   (15,four ++ four.map (·+5) ++ four.map (·+10))]

end CertifiedExamples

open CertifiedExamples

def main (args : List String) : IO UInt32 := do
  let (events,args) := match args with
    | "--events" :: rest => (true,rest)
    | _ => (false,args)
  if args.isEmpty then
    let header := "mask status events stages"
    IO.println (if events then header ++ " sequence" else header)
    for (n,a) in fixtures do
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
