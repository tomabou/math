import Rank2.UniformDense.Empty

/-! The input uses a physical vector of matrix handles. Index 0 is
unrestricted and never goes through the pivot code. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {h h' : K → ℕ}

abbrev Input (K : Type) (n p m : ℕ) := Vector (Grid K n p) (m+1)
abbrev Results (K : Type) (n p m : ℕ) := Vector (Pair K n p) m

def buffers (a : Input K n p m) : Buffers n p m K := fun i => block (a.get i)
def bundle (v : Results K n p m) : Bundle n p m K := fun i => panels (v.get i)

variable [DecidableEq K] {v : Input K n p m}

/-- Increment k, load the coefficient handle via its address, and
dispatch the two scans. -/
def visit (h : K → ℕ) (v : Input K n p m) (k : Fin m) : Run (Pair K n p) :=
  tick 4 <| split h (v.get k.succ)

/-- Charge both dimension tests, the disjunction and branch, and
transfer to the relevant procedure. -/
def process (h : K → ℕ) (v : Input K n p m) : Run (Results K n p m) :=
  tick 7 <| if n = 0 ∨ p = 0 then repeated h n p m else fill (visit h v)

def processW (n p m : ℕ) := 700*(m*n*p)+130*extent n p m

theorem visit_ok (ha : Low g b (buffers v)) (hp : Promise 2 (buffers v)) (k : Fin m) :
    Post (visit (height g) v k) (4+splitW n p) (ceiling b)
      (fun z => Pieces g (ceiling b) (Matrix.of (buffers v k.succ)) (panels z)) :=
  (split_ok (v.get k.succ) (ha k.succ) (hp k)).tick 4

theorem process_ok (ha : Low g b (buffers v)) (hp : Promise 2 (buffers v)) :
    Post (process (height g) v) (processW n p m) (ceiling b)
      (fun z => Proper g (ceiling b) (buffers v) (bundle z)) := by
  unfold process processW
  split
  next h₀ =>
    exact ((repeat_ok g b (buffers v) h₀).tick 7).mono
      (by have := repeat_linear n p m; unfold extent at *;omega) le_rfl
  next h₀ =>
    have hs := split_linear (n:=n) (p:=p) (by omega) (by omega)
    have ht := Nat.mul_le_mul_left m hs
    exact ((fill_ok (visit_ok ha hp)).tick 7).mono (by
      unfold fillW extent
      ring_nf at ht ⊢
      omega) le_rfl

theorem process_same (v : Input K n p m) : Same (process h v) (process h' v) := by
  unfold process
  apply Same.tick
  split
  · exact repeat_same n p m
  exact fill_same fun k => (split_same (v.get k.succ)).tick 4

end Rank2.UniformDense
