import GMP.Adaptive.Program
import GMP.Screen.Exact

/-!
# The volume cutoff on connected loopless inputs

Both inputs have seven pair labels, no repeated unordered pair type,
edge multiplicity at most two and maximum degree five. Every vertex
except 0 has a smaller neighbor, so following such neighbors proves
connectivity. The final three labels each consist of parallel edges.
They disappear in simplification, leaving the same four usable labels.

At L = 2 the gate compares S = 1 + N + M with 16. The first observer
stops before the general call on S = 15, and the second observer
returns the complete optimal result and trace on S = 16. A separate
four-label continuation finishes the first run. Every event is
compared with the corresponding fixed-cutoff execution plus the
25 additional events.
-/

namespace GMP.Adaptive.Connected

def four : Array ℕ := #[0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4]

def common : Array ℕ := four ++ #[0,5,0,5, 5,6,5,6]

def below : GMP.Input := (7, common ++ #[2,3,2,3])
def above : GMP.Input := (8, common ++ #[6,7,6,7])

def optimum : Array Bool := #[false,true,true,false,false,false,false]

/-! ## Direct checks on the original labels -/

def edge (x : GMP.Input) (i : ℕ) : ℕ × ℕ :=
  let u := x.2[2*i]?.getD x.1
  let v := x.2[2*i+1]?.getD x.1
  (min u v, max u v)

def same (x : GMP.Input) (i j : ℕ) : Bool :=
  let a := edge x (2*i)
  let b := edge x (2*i+1)
  let c := edge x (2*j)
  let d := edge x (2*j+1)
  (a == c && b == d) || (a == d && b == c)

def degrees (x : GMP.Input) : List ℕ :=
  (List.range x.1).map fun v => x.2.toList.count v

def shape (x : GMP.Input) : Bool :=
  let es := List.range 14
  let ps := List.range 7
  x.2.size == 28 &&
    es.all (fun i =>
      let e := edge x i
      decide (e.1 < e.2) && decide (e.2 < x.1) &&
        decide ((es.filter fun j => edge x j == e).length ≤ 2)) &&
    ps.all (fun i =>
      ((edge x (2*i) == edge x (2*i+1)) == decide (4 ≤ i)) &&
        ps.all (fun j => (i == j) == same x i j)) &&
    (List.range x.1).all (fun v =>
      v == 0 || es.any (fun i => (edge x i).2 == v && decide ((edge x i).1 < v))) &&
    (degrees x).all (fun d => decide (d ≤ 5))

#guard below.1 + below.2.size/4 + 1 == 15
#guard above.1 + above.2.size/4 + 1 == 16
#guard shape below
#guard shape above
#guard degrees below == [5,4,5,4,4,4,2]
#guard degrees above == [5,4,3,2,4,4,4,2]

/-- A separate component recoloring test. Mask bit i selects label i.
An edge with endpoints already in the same component creates a cycle. -/
def addEdge (x : GMP.Input) (mask : ℕ) (state : Option (Array ℕ)) (i : ℕ) :
    Option (Array ℕ) :=
  if mask / 2^(i/2) % 2 == 0 then state else
  state.bind fun colors =>
    let e := edge x i
    let a := colors[e.1]?.getD x.1
    let b := colors[e.2]?.getD x.1
    if a == b then none else some (colors.map fun c => if c == a then b else c)

def feasible (x : GMP.Input) : List ℕ :=
  let init := some (List.range x.1).toArray
  (List.range 128).filter fun mask =>
    ((List.range 14).foldl (addEdge x mask) init).isSome

-- Among all 128 masks only 6 = 2¹ + 2² is feasible with at least two selected labels.
#guard feasible below == [0,1,2,4,6,8]
#guard feasible above == [0,1,2,4,6,8]
#guard ((List.range 7).map fun j => 6 / 2^j % 2 == 1).toArray == optimum

/-! ## Contributions of one surviving component -/

open Cost Reduction.ArrayCode in
/-- Offer a local mask from low indices to high indices, using the
same four walks and component updates as the increasing greedy scan. -/
def contributions (choice : ℕ) : ℕ × ℕ :=
  let step (u : Cells × ℕ × ℕ) (i : ℕ) :=
    if choice / 2^i % 2 == 0 then u else
    let p := (readPair four i).1
    let plan := (Greedy.plan u.1.2 (Greedy.locate u.1.1 p).1).1
    let yes := (Greedy.passes plan).1
    (if yes then (Greedy.commit u.1 plan).1 else u.1,
     u.2.1 + if yes then 1 else 0,
     u.2.2 + Screen.pairDepth u.1.1 u.1.1.size p)
  ((List.range 4).foldl step ((Greedy.start 5).1,0,0)).2

def trials : List (ℕ × ℕ) := (List.range 16).map contributions

#guard trials.map Prod.fst == [0,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1]
#guard trials.map Prod.snd == [0,0,0,3,0,1,0,4,0,1,2,4,2,2,3,5]
#guard (trials.map Prod.fst).sum == 17
#guard (trials.map Prod.snd).sum == 27

/-! ## Executing the actual scalar programs -/

def observed (x : GMP.Input) (allow : Bool) (prepareCost steps : ℕ) : Bool :=
  let z := prepare.eval x
  let t := (test 2).eval z.1
  let a := probe 2 x
  let c := if allow then 4 else 2
  let old := Compact.probe c x
  let rest := old.2.drop (z.2.length+1)
  let inner := Shortcut.probe (Shortcut.tests c) (5,four)
  z.1.1 == x.1 && z.1.2.1 == #[0,1,2,3,0,0,0] && z.1.2.2 == (5,four) &&
    z.2.length == prepareCost &&
    t.1.2 == allow && t.2.length == 23 &&
    inner.2.length == (if allow then 7687 else 2197) &&
    a.2.length == steps && a.2.length == old.2.length + 25 &&
    old.2.take (z.2.length+1) == z.2 ++ [.assign] &&
    a.2 == z.2 ++ .assign :: (t.2 ++ [.assign,.guard] ++ rest) &&
    match a.1 with
    | .inr s => !allow && s.2 == (5,four)
    | .inl bits => allow && bits == optimum

#guard (Screen.front.eval (5,four)).2.length + 2 == 540
#guard ((SpanCheck.front false).eval (5,four)).2.length + 2 == 833
#guard ((SpanCheck.front true).eval (5,four)).2.length + 2 == 803
#guard ((Enumerate.front 2).eval (5,four)).2.length + 2 == 21
#guard observed below false 4481 6708
#guard observed above true 4540 12434

/-- Only for the particular reduced input with four labels.
Project the enumerated mask after the same assignment and guard. -/
def tail : GraphicCode :=
  Shortcut.compile [Enumerate.front 4] (.input .fst (.alloc .bit .arg (.lit .bit false)))

#guard (tail.eval (5,four)).1 == #[false,true,true,false]
#guard (tail.eval (5,four)).2.length == 5511

def completeRun (x : GMP.Input) (steps : ℕ) : Bool :=
  let z := (algorithm 2 tail).eval x
  let resumed := Compact.resume Compact.back tail (probe 2 x)
  z.1 == optimum && z.2.length == steps && z == resumed

-- The unfinished run adds 5,511 events for enumeration and 177 for restoration.
#guard completeRun below (6708 + 5511 + 177)
#guard completeRun above 12434

#guard
  let a := probe 2 below
  let z := (algorithm 2 tail).eval below
  match a.1 with
  | .inl _ => false
  | .inr (ids,g) =>
    let r := tail.eval g
    let last := Compact.back ids r.1
    last.2.length == 176 && z.2.length == 12396 &&
      z.2 == a.2 ++ (r.2 ++ .assign :: last.2)

-- The volume test runs before the zero-label test. With d = 0 it adds 17.
#guard ((algorithm 2 tail).eval (0,#[])).2.length == 137
#guard ((algorithm 2 tail).eval (3,#[0,0,0,0])).1 == #[false]
#guard ((algorithm 2 tail).eval (3,#[0,0,0,0])).2.length == 831

/-! ## The arithmetic in the disjoint product

These identities simplify the sums in the paper, with a = 5t, k = 4t,
q = 2t, d = max(k-L,0). They concern the arithmetic once the per-copy contributions have been counted.
-/

def firstThree (t : ℕ) : ℕ :=
  (31 + 10*(5*t) + 96*(4*t) + 33*t + 7*(6*t)) +
  (18 + 10*(5*t) + 159*(4*t) + 31*t + 7*(6*t+8*t)) +
  (18 + 10*(5*t) + 155*(4*t) + 31*t + 7*(5*t+7*t))

def fourth (t : ℕ) : ℕ :=
  13 + 7*(4*t) + 2^(4*t)*(17 + 10*(5*t) + 57*(4*t)) +
    33*(17*t*16^(t-1)) + 7*(27*t*16^(t-1))

theorem admitted_charge (N M t d : ℕ) (ht : 0 < t) :
    (131 + 59*N + 517*M + 116*(4*t) + 6*(5*t) + 3*(2*t)) +
      firstThree t + fourth t + (17 + 4*d) =
    228 + 59*N + 517*M + 2637*t + 4*d + (272 + 5198*t)*16^(t-1) := by
  have volume : (2:ℕ)^(4*t) = 16*16^(t-1) := by
    rw [pow_mul,show (2:ℕ)^4 = 16 by decide]
    cases t with
    | zero => omega
    | succ t => rw [Nat.succ_sub_one,pow_succ,mul_comm]
  unfold firstThree fourth
  rw [volume]
  ring

theorem missed_charge (N M t d : ℕ) :
    (111 + 59*N + 504*M + 101*(4*t) + 6*(5*t)) +
      firstThree t + (9+3*(4*t)) + (17+4*d) =
    204 + 59*N + 504*M + 2555*t + 4*d := by
  unfold firstThree
  ring

end GMP.Adaptive.Connected

