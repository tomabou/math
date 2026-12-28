import GMP.Adaptive.Program

/-!
# First simplify, then run the four stopping tests

The fixed cutoff is eight retained labels. Use --adaptive to test the
input volume as well, or --compare to see both results on each line.
On success all original output bits have been restored. A continuation
line stops before the call on the reduced graph. Use --events to print
the operation classes in chronological order.
-/

namespace SimplifiedExamples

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

inductive Mode where
  | fixed | adaptive | compare
deriving BEq

def options : List String → Mode × Bool × List String
  | "--events" :: "--adaptive" :: xs | "--adaptive" :: "--events" :: xs => (.adaptive,true,xs)
  | "--events" :: "--compare" :: xs | "--compare" :: "--events" :: xs => (.compare,true,xs)
  | "--events" :: xs => (.fixed,true,xs)
  | "--adaptive" :: xs => (.adaptive,false,xs)
  | "--compare" :: xs => (.compare,false,xs)
  | xs => (.fixed,false,xs)

def showLog (events : Bool) (r : Log Compact.Result) : String :=
  let result := match r.1 with
    | .inl mask => bits mask ++ " optimal"
    | .inr _ => "- continue"
  let tail := if events then " " ++ String.ofList (r.2.map letter) else ""
  s!"{result} {r.2.length}{tail}"

def report (mode : Mode) (events : Bool) (n : ℕ) (a : Array ℕ) : Option String :=
  if Endpoints.Valid n (a.size/4) a then
    some <| match mode with
      | .fixed => showLog events (Compact.probe 8 (n,a))
      | .adaptive => showLog events (Adaptive.probe 8 (n,a))
      | .compare => showLog events (Compact.probe 8 (n,a)) ++ " | " ++
          showLog events (Adaptive.probe 8 (n,a))
  else none

def sample (mode : Mode) (events : Bool) (args : List String) : Option String := do
  let n :: a ← args.mapM String.toNat? | none
  report mode events n a.toArray

def four : Array ℕ := #[0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4]

/-- Ten distinct usable pairs. The volume is exactly 4^(10-8). -/
def ten : Array ℕ :=
  #[0,4,1,4, 0,1,0,2, 1,3,3,4, 0,1,0,4, 0,1,1,2,
    0,1,1,4, 0,1,2,4, 0,2,0,4, 0,2,1,2, 1,2,2,4]

def fixtures : List (ℕ × Array ℕ) :=
  [(0,#[]),
   (4,#[0,0,1,2, 0,1,1,0]),
   (6,#[0,1,1,2, 2,1,1,0, 1,2,0,1]),
   (5,four),
   (16,four ++ four ++ four),
   (15,four ++ four.map (·+5) ++ four.map (·+10))]

end SimplifiedExamples

open SimplifiedExamples

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println "lean --run examples/Simplified.lean [--adaptive|--compare] [--events] [--batch FILE | N ENDPOINTS...]"
    IO.println "Each input has N vertices and four zero-based endpoints per pair. Omit it to run examples."
    IO.println "Comparison prints the fixed cutoff on the left and the adaptive cutoff on the right."
    return 0
  let (mode,events,args) := options args
  if args.isEmpty then
    let header := "mask status events" ++ if events then " sequence" else ""
    IO.println (if mode == .compare then s!"fixed {header} | adaptive {header}" else header)
    let cases := if mode == .fixed then fixtures else fixtures ++ [(5,ten)]
    for (n,a) in cases do
      IO.println ((report mode events n a).getD "invalid")
    return 0
  if let ["--batch",path] := args then
    for row in ← IO.FS.lines path do
      IO.println ((sample mode events (row.splitOn " ")).getD "invalid")
    return 0
  let some line := sample mode events args | do
    IO.eprintln "Supply a vertex count followed by four in-range endpoints per pair."
    return 1
  IO.println line
  return 0
