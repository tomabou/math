import FastLDMI.TS2.Write.Age

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Write

open Physical
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {a n m l : ℕ} {s : Bool} {r i j b c : Fin a}
    {z y x : State a K} {E : Clock.Edits a K}

variable {R : Fin a → Value K}

variable {d : Fin n → Fin a} {V : Fin n → Value K}

variable {p : Package a K} {t : Fin l → Fin n} {U : Fin l → Fin n → Value K} {k : Fin l}

structure Grid (n l : ℕ) (K : Type) where
  row : Fin l → Fin n → Value K
  col : Fin l → Fin n → Value K
  height : Fin n → ℕ

structure Match (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (M : Fin n → Fin n → Value K) (w : Fin n → ℕ) (f : Grid n l K) : Prop where
  row : ∀ i j, f.row i j = M (t i) j
  col : ∀ i j, f.col i j = M j (t i)
  age : f.height = w
  rest : ∀ i j, (∀ k, t k ≠ i) → (∀ k, t k ≠ j) → M i j = atCell z (d i) (d j)

structure Fixed (z y : State a K) (d : Fin n → Fin a) : Prop where
  age : ∀ i, (∀ u, d u ≠ i) → y.height i = z.height i
  cell : ∀ i j, ((∀ u, d u ≠ i) ∨ ∀ v, d v ≠ j) → atCell y i j = atCell z i j

structure Filled (z y : State a K) (d : Fin n → Fin a)
    (M : Fin n → Fin n → Value K) (w : Fin n → ℕ) : Prop extends Fixed z y d where
  age_on : ∀ i, y.height (d i) = w i
  cell_on : ∀ i j, atCell y (d i) (d j) = M i j

def rows (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (f : Grid n l K) :=
  (run true d t f.row (z,[])).val

def cols (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (f : Grid n l K) :=
  (run false d t f.col (rows z d t f)).val

def execute (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (f : Grid n l K) := do
  let e ← Pulse.join z ([] : Clock.Edits a K)
  let U ← ref f.row
  let x ← run true d t U e
  let V ← ref f.col
  let y ← run false d t V x
  let w ← ref f.height
  finish d w y

theorem execute_val (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (f : Grid n l K) :
    (execute z d t f).val = (finish d f.height (cols z d t f)).val := rfl

theorem execute_time (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (f : Grid n l K) (b : n ≤ a) :
    (execute z d t f).time ≤ 300*(a+1)*(l+1) := by
  have r := run_time true d t f.row (z,[])
  have c := run_time false d t f.col (rows z d t f)
  have h := finish_time d f.height (cols z d t f)
  unfold cols rows at *
  simp only [execute,bind_time,bind_val,Pulse.join,ref_val,ref_time]
  linarith only [r,c,h,b,Nat.mul_le_mul_right l b,Nat.zero_le l,Nat.zero_le a,Nat.zero_le (a*l)]

end Write

end
end FastLDMI.TS2
