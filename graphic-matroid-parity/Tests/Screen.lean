import GMP.Screen.Verify

/-!
# Regression cases for the executable branch

The dummy continuation makes it easy to tell which branch ran. On a
miss it uses the original vertex count. The proof of the general solver
uses the full parity algorithm as continuation.
-/

namespace GMP.Screen.Examples

open GMP.Execution

private def dummy : GraphicCode := .alloc .bit (.fst .arg) (flag true)

private def hit (x : GMP.Input) (expected : Array Bool) (cost : ℕ) : Bool :=
  match probe x with
  | some z => z.1 == expected && z.2.length == cost && (compile dummy).eval x == z
  | none => false

#guard hit (0,#[]) #[] 31
#guard hit (2,#[0,1,1,0]) #[false] 147
#guard hit (6,#[0,1,1,2]) #[true] 220
#guard hit (5,#[0,1,2,3, 0,1,1,2, 2,3,3,4]) #[false,true,true] 470
#guard hit (9,#[0,2,0,3, 0,6,0,7, 0,1,0,2, 0,3,0,4, 0,5,0,6, 0,7,0,8])
  #[false,false,true,true,true,true] 920
#guard hit (9,#[0,4,0,2, 3,7,8,7, 1,3,5,7, 4,5,6,7, 0,1,2,3])
  #[false,true,true,true,true] 803

private def miss (x : GMP.Input) (bits : Array Bool) (cost : ℕ) : Bool :=
  let a := front.eval x
  let t := dummy.eval x
  let z := (compile dummy).eval x
  (probe x).isNone && a.1.1 == (x,bits) && a.2.length + 2 == cost &&
    z.1 == t.1 && z.2 == a.2 ++ .assign :: .guard :: t.2 && z.2.length == cost + t.2.length

-- The first guess is optimal. The second is strictly suboptimal.
#guard miss (5,#[0,1,1,2, 0,1,1,2]) #[false,true] 320
#guard miss (5,#[2,3,3,4, 0,1,1,2, 0,1,2,3]) #[false,false,true] 423

/- Two complete traces with the same outcome and event counts.
   Reversing the first edge of a rejected pair changes the order of the
   endpoint walks. Event 342, numbered from zero, distinguishes them. -/

private def tally (es : List Event) : List ℕ :=
  ([.arithmetic,.compare,.field,.zeroTest,.logic,.load,.store,.assign,.guard] :
    List Event).map (fun e => es.count e)

private def exampleRuns : Bool :=
  match probe (5, #[0,3,1,2, 1,3,3,4, 0,1,2,3]),
        probe (5, #[3,0,1,2, 1,3,3,4, 0,1,2,3]) with
  | some (s,x), some (t,y) =>
    s == #[false,true,true] && s == t &&
    x.length == 463 && y.length == 463 &&
    tally x == [55,35,0,0,10,63,28,192,80] && tally x == tally y &&
    x.take 342 == y.take 342 &&
    x[342]? == some .arithmetic && y[342]? == some .assign
  | _, _ => false

#guard exampleRuns

end GMP.Screen.Examples
