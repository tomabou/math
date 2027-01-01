import ULoop
import UElimState

/-! # Controller for rectangular elimination

The four rank-one changes in a pivot step use only the old arrays.
Both lists of pivot indices are tabulated anew so later index reads
have constant cost. The number of columns bounds the number of pivots.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

variable {J K : Type}

namespace Pivoting

def prepend {r : ℕ} (i : J) (f : Fin r → J) : Job (Fin (r+1) → J) :=
  Job.tab (fun a => pure ((Fin.cons i f : Fin (r+1) → J) a))

variable [Ix J] [Ix K]

def update (pos : Bool) (A : Matrix J K Slot) (p : Slot)
    (x : J → Slot) (y : K → Slot) : Job (Matrix J K Slot) :=
  Job.matrix fun i j => cell pos (A i j) p (x i) (y j)

def probe (S : Matrix J K Slot) : Job (Option (J × K)) :=
  Job.scan (fun e : J × K => do
    let nz ← Job.nz (S e.1 e.2)
    pure (if nz then some e else none))

def step (w : State J K) (i : J) (j : K) : Job (State J K) := do
  let p := w.residual i j
  let x := w.right.col j
  let y := w.left.row i
  let s := w.residual.col j
  let t := w.residual.row i
  let G ← update true w.result.inv p x y
  let L ← update false w.left p s y
  let R ← update false w.right p x t
  let S ← update false w.residual p s t
  let f ← prepend i w.result.f
  let g ← prepend j w.result.g
  pure ⟨⟨w.result.r + 1,f,g,G⟩,L,R,S⟩

def loop : ℕ → State J K → Job (ElimResult J K)
  | 0, w => pure w.result
  | n+1, w => do
    let _ ← Job.visit
    match ← probe w.residual with
    | none => pure w.result
    | some e =>
      let next ← step w e.1 e.2
      loop n next

def zeros (J K : Type) [Ix J] [Ix K] : Job (Matrix J K Slot) :=
  Job.matrix fun _ _ => pure 0

def eye (J : Type) [Ix J] [DecidableEq J] : Job (Matrix J J Slot) :=
  Job.matrix fun i j => pure (if i = j then 1 else 0)

def start [DecidableEq J] [DecidableEq K] (A : Matrix J K Slot) : Job (State J K) := do
  let G ← zeros K J
  let L ← eye J
  let R ← eye K
  pure ⟨⟨0,Fin.elim0,Fin.elim0,G⟩,L,R,A⟩

end Pivoting

variable [Ix J] [Ix K] [DecidableEq J] [DecidableEq K]

/-- Return rank, row and column indices and a generalized inverse. -/
def Job.elim (A : Matrix J K Slot) : Job (ElimResult J K) := do
  let w ← Pivoting.start A
  Pivoting.loop (Ix.size K + 1) w

/-- In the square case the final rank comparison distinguishes invertibility. -/
def Job.squareInv (A : Matrix J J Slot) : Job (Option (Matrix J J Slot)) := do
  let z ← Job.elim A
  let _ ← Job.visit
  pure (if z.r = Ix.size J then some z.inv else none)

end SymbolicRank.Uniform
