import FastLDMI.TS2.Cross.Response

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

variable {v : Sound z d t π Z s h k w B f}

variable {g : Fin n → Fin n} {D : Finset (Fin l)} {L : List (Fin l)}

variable {Q : Tables n l}

def west (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) :=
  if side then ((old z d).submatrix t id)ᵀ else Z.add

def east (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) :=
  if side then (Z.add.submatrix t id)ᵀ else (old z d).submatrix t t

def values (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) := west z d t Z side * east z d t Z side

theorem values_row (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (i : Fin n) (r : Fin l) :
    values z d t Z true i r = avg z d t Z (t r) i := rfl

theorem values_col (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (i : Fin n) (r : Fin l) :
    values z d t Z false i r = avg z d t Z i (t r) := by
  rw [avg,dotProduct_comm]
  rfl

def leftCell (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) (i : Fin n) (j : Fin l) :=
  test side (fun _ => do
    let x ← read t j
    let y ← read d x
    let b ← read d i
    cell z.grade y b) (fun _ => cell Z.add i j)

def rightCell (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) (i j : Fin l) := do
  let y ← read t j
  test side (fun _ => cell Z.add y i) fun _ => do
    let x ← read t i
    let r ← read d x
    let c ← read d y
    cell z.grade r c

def left (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) :=
  fill (Strip.fin n) (Strip.fin l) (leftCell z d t Z side)

def right (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) :=
  fill (Strip.fin l) (Strip.fin l) (rightCell z d t Z side)

theorem left_ok (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) :
    (left z d t Z side).Ensures (· = west z d t Z side) (6+n*(8+l*25)) := by
  constructor
  · cases side <;> rfl
  refine (fill_time _ _ (n:=21) ?_).trans ?_
  · intro i j
    cases side <;> exact Nat.le_of_ble_eq_true rfl
  simp only [Strip.fin_len];exact le_rfl

theorem right_ok (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (side : Bool) :
    (right z d t Z side).Ensures (· = east z d t Z side) (6+l*(8+l*29)) := by
  constructor
  · cases side <;> rfl
  refine (fill_time _ _ (n:=25) ?_).trans ?_
  · intro i j
    cases side <;> exact Nat.le_of_ble_eq_true rfl
  simp only [Strip.fin_len];exact le_rfl

end Cross

end
end FastLDMI.TS2
