import RPrograms

/-!
# End-to-end tests of the first-order controllers

After building the library, run `lake env lean --run RTests.lean` and
`lake env lean --run RTests.lean two` for the larger two-variable case.
For each pencil, compare the three executions of the solver. The
address program and erased command agree on trace cost. The charged
interpreter also counts the work on index words and array handles.
All three must return identical ranks, labels, pivot arrays, tapes
and peak heights. The checks require no traversal of unused branches.

The cofactor reference enumerates the three-value grid. The auxiliary
test checks an identity at degree bound two, avoiding the much larger
universal bound for a general symbolic rank problem.
-/
set_option autoImplicit false
open SymbolicRank SymbolicRank.Edmonds SymbolicRank.Uniform SymbolicRank.Indexed
namespace ControllerTests

variable {m n p : ℕ} {F : Type} [Field F]

/-- Cofactor expansion in the exact order of the supplied row and column lists.
The determinant of the empty minor is one. -/
private def minor (A : Rect n p F) : List (Fin n) → List (Fin p) → F
  | [], cs => if cs.isEmpty then 1 else 0
  | i :: rs, cs =>
    cs.zipIdx.foldl (fun acc jk =>
      let term := A i jk.1 * minor A rs (cs.eraseIdx jk.2)
      if jk.2 % 2 == 0 then acc + term else acc - term) 0

private def evaluate (d : Input m n p F) (x : Fin m → F) : Rect n p F :=
  Matrix.of fun i j =>
    (List.finRange m).foldl (fun a k => a + x k * d.B k i j) (d.A i j)

/-- Enumerate the label assignments, including the unique empty assignment. -/
private def assignments : (m : ℕ) → List (Fin m → Fin 3)
  | 0 => [Fin.elim0]
  | m+1 => (assignments m).flatMap fun v =>
    (List.finRange 3).map fun i => Fin.cons (α := fun _ => Fin 3) i v

variable [DecidableEq F]

private def byMinors (A : Rect n p F) : ℕ :=
  let possible := (List.range (min n p + 1)).reverse
  (possible.find? fun k =>
    ((List.finRange n).sublistsLen k).any fun rs =>
      ((List.finRange p).sublistsLen k).any fun cs =>
        decide (minor A rs cs ≠ 0)).getD 0

private def indices : Word → Option (List ℕ)
  | .vec a => a.toList.mapM fun d => match d with
    | .num i => some i
    | _ => none
  | _ => none

private def decode : Word → Option (ℕ × List ℕ × List ℕ × List ℕ)
  | .pair (.num r) (.pair rows (.pair cols labels)) => do
    return (r,← indices rows,← indices cols,← indices labels)
  | _ => none

private def checkAnswer [Height F] [Repr F] (name : String) (d : Input m n p F)
    (grid : Fin 3 → F) (expected : ℕ) (result : Outcome F (Answer m n p))
    (code : Cmd) (s : Tape F) : IO Unit := do
  let arg := dims m n p
  let trace := (code.erase arg).runTail s
  let out := code.exec arg s
  unless (List.finRange m).all (fun i => byMinors (d.B i) ≤ 2) do
    throw <| IO.userError s!"{name} violates the coefficient rank bound"
  let a := result.val
  let rows := List.ofFn a.rows
  let cols := List.ofFn a.cols
  let x := grid ∘ a.labels
  let A := evaluate d x
  let det := minor A rows cols
  let best := (assignments m).foldl (fun r labels =>
    max r (byMinors (evaluate d (grid ∘ labels)))) 0
  unless best == expected && a.rank == expected do
    throw <| IO.userError s!"{name} expected rank {expected}, got {a.rank}, grid maximum {best}"
  unless byMinors A == expected do
    throw <| IO.userError s!"{name} returned a point of the wrong rank"
  unless rows.Nodup ∧ cols.Nodup ∧ det ≠ 0 do
    throw <| IO.userError s!"{name} returned an invalid minor"
  let expectedWord := some (a.rank,rows.map Fin.val,cols.map Fin.val,(List.ofFn a.labels).map Fin.val)
  unless decode out.val == expectedWord && decode trace.val == expectedWord do
    throw <| IO.userError s!"{name} returned a different certificate from the address program"
  unless out.tape.data == result.tape.data && trace.tape.data == result.tape.data &&
      out.peak == result.peak && trace.peak == result.peak do
    throw <| IO.userError s!"{name} failed the tape or height comparison"
  unless result.cost == trace.cost && trace.cost ≤ out.cost &&
      out.cost ≤ code.factor * (trace.cost + 1) do
    throw <| IO.userError s!"{name} failed the cost comparison"
  IO.println (s!"PASS {name}  rank={a.rank}  labels={List.ofFn a.labels}  point={reprStr (List.ofFn x)}  " ++
    s!"rows={rows}  cols={cols}  det={reprStr det}  trace={result.cost}  steps={out.cost}  peak={result.peak}")

private def rational (name : String) (d : Input m n p ℚ) (expected : ℕ) : IO Unit :=
  checkAnswer name d (fun i => (i.val : ℚ)) expected
    ((Job.rational m n p).runTail (Tape.init d.data))
    algorithms.overQ (Tape.init d.data)

/- Use the executable operations on residues already available from UEntry.
The primality and inverse obligations are checked by Lean. -/
set_option maxRecDepth 4096 in
private theorem prime1009 : Nat.Prime 1009 := by decide

local instance : Field (ZMod 1009) where
  exists_pair_ne := ⟨0,1,by decide⟩
  inv_zero := ZMod.inv_zero _
  mul_inv_cancel a ha := by
    have h := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha))
      (ZMod.val_lt a)
    have c := (prime1009.coprime_iff_not_dvd.mpr h).symm
    rw [ZMod.mul_inv_eq_gcd,c.gcd_eq_one,Nat.cast_one]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

local instance : Height (ZMod 1009) := trivialHeight _

/-- The supplied grid starts with 0, 2, 4. Only its middle label makes
the diagonal matrix with entries x and x-4 nonsingular. -/
private def supplied : IO Unit := do
  let d : Input 1 2 2 (ZMod 1009) := ⟨!![0,0;0,-4],fun _ => !![1,0;0,1]⟩
  let grid : Fin (gridSize 1) → ZMod 1009 := fun i => 2 * (i.val : ZMod 1009)
  unless (List.ofFn grid).Nodup do
    throw <| IO.userError "The supplied grid contains repeated values"
  let result := (Job.supplied 1 2 2).runTail (Tape.init (fullData (d,grid)))
  checkAnswer "F_1009, x(x-4)" d (fun i => grid (Fin.castLE (grid_three 1) i)) 2 result
    algorithms.withGrid (Tape.init (fullData (d,grid)))

namespace Auxiliary

/-- Evaluate ((t+1)t)/t − (t+1) with all four operations and a zero test. -/
def test (x : Slot) : Job Bool := do
  let z ← Job.add x 1
  let p ← Job.mul z x
  let q ← Job.div p x
  let d ← Job.sub q z
  Job.isZero d

def build {E : Type} {γ : Env E} {x : E → Slot} (hx : Wire γ x) :
    Makes γ (fun w => test (x w)) (fun _ => bit) := by
  unfold test
  refine (Makes.add hx Wire.one).bind ?_
  intro D δ σ s z hz
  refine (Makes.mul hz (hx.sub s)).bind ?_
  intro T ε τ t p hp
  refine (Makes.div hp (hx.sub (s.trans t))).bind ?_
  intro U η υ u q hq
  refine (Makes.subGate hq (hz.sub (t.trans u))).bind ?_
  intro Z ζ ρ _ d hd
  exact Makes.isZero hd

def checked : Makes (fun _ : Unit => .num 0)
    (fun _ => Job.runAux 2 0 (test (.cell 0))) (fun _ => bit) :=
  (build (Num.lit 0).cell).runAux (Num.lit 2) (Num.lit 0)

def run : IO Unit := do
  let s : Tape ℚ := ⟨#[]⟩
  let a := checked.1.exec (.num 0) s
  let b := (Job.runAux 2 0 (test (.cell 0))).runTail s
  let trace := (checked.1.erase (.num 0)).runTail s
  unless a.val.bool && b.val && trace.val.bool &&
      a.tape.data == b.tape.data && trace.tape.data == b.tape.data &&
      a.peak == b.peak && trace.peak == b.peak && trace.cost == b.cost &&
      b.cost ≤ a.cost && a.cost ≤ checked.1.factor * (b.cost + 1) do
    throw <| IO.userError "Auxiliary simulation failed"
  IO.println s!"PASS auxiliary field  trace={b.cost}  steps={a.cost}  peak={a.peak}"

end Auxiliary

def run : IO Unit := do
  IO.println s!"Structural factors   withGrid={algorithms.withGrid.factor}  overQ={algorithms.overQ.factor}  anyField={algorithms.anyField.factor}"
  rational "empty" (⟨0,fun _ => 0⟩ : Input 0 0 0 ℚ) 0
  rational "no rows" (⟨0,fun _ => 0⟩ : Input 1 0 2 ℚ) 0
  rational "constant rectangular" (⟨!![1,2,3;2,4,6],fun _ => 0⟩ : Input 0 2 3 ℚ) 1
  rational "zero pencil" (⟨0,fun _ => 0⟩ : Input 1 2 2 ℚ) 0
  rational "dependent rows for every x"
    (⟨!![1/2,0;1,0],fun _ => !![0,1;0,2]⟩ : Input 1 2 2 ℚ) 1
  rational "x" (⟨!![0],fun _ => !![1]⟩ : Input 1 1 1 ℚ) 1
  rational "x(x+1)" (⟨!![0,0;0,1],fun _ => !![1,0;0,1]⟩ : Input 1 2 2 ℚ) 2
  supplied
  Auxiliary.run

def two : IO Unit := do
  rational "two rank-one terms"
    (⟨0,![!![1,0;0,0],!![0,0;0,1]]⟩ : Input 2 2 2 ℚ) 2

end ControllerTests

def main (args : List String) : IO Unit := do
  match args with
  | [] => ControllerTests.run
  | ["two"] => ControllerTests.two
  | _ => throw <| IO.userError "Expected no argument or the word two"
