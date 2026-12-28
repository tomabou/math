import GMP.Adaptive.Program

/-!
# Crossing the volume threshold by adding a single isolated vertex

Both instances have the same four pairs and the same reduced graph.
The graph with ten vertices has volume 15 and the one with eleven
has volume 16. With L = 2 both tests use exactly two divisions.
-/

namespace GMP.Adaptive.Threshold

def four : Array ℕ := #[0,4,1,4,0,1,0,2,1,3,3,4,1,2,2,4]

def check (n : ℕ) (accept : Bool) (steps : ℕ) : Bool :=
  let x := (n,four)
  let z := prepare.eval x
  let t := (test 2).eval z.1
  let a := probe 2 x
  let old := Compact.probe (if accept then 4 else 2) x
  let rest := old.2.drop (z.2.length+1)
  t.1.2 == accept && t.2.length == 23 && a.2.length == steps &&
    a.2 == z.2 ++ .assign :: (t.2 ++ [.assign,.guard] ++ rest) &&
    a.2.length == old.2.length + 25 &&
    match a.1 with
    | .inr s => !accept && s.2 == (5,four)
    | .inl b => accept && b == #[false,true,true,false]

#guard check 10 false 5373
#guard check 11 true 11060

end GMP.Adaptive.Threshold
