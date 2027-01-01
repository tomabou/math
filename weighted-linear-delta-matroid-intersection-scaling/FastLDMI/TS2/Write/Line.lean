import FastLDMI.TS2.Write.Cell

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

def piece (s : Bool) (r : Fin a) (R : Fin a → Value K) (j : Fin a) (z : State a K) := do
  let v ← read R j
  write s z r j v

def assign (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) (L : List (Fin a)) :=
  roll L ref z (piece s r R)

theorem assign_time (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K)
    (L : List (Fin a)) : (assign s z r R L).time ≤ 3+L.length*56 := by
  refine roll_le _ _ _ (n:=1) (m:=49) (fun _ => le_rfl) ?_
  intro j y
  rw [piece,bind_time]
  exact Nat.add_le_add_left (write_time ..) 4

theorem assign_age (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K)
    (L : List (Fin a)) : (assign s z r R L).val.height = z.height := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change (write s (assign s z r R L).val r j (R j)).val.height = _
    exact (write_age ..).trans ih

theorem assign_read (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K)
    (L : List (Fin a)) (i j : Fin a) :
    get s (assign s z r R L).val i j =
      if i = r ∧ j ∈ L then R j else get s z i j := by
  induction L with
  | nil => simp [assign,roll]
  | cons k L ih =>
    change get s (write s (assign s z r R L).val r k (R k)).val i j = _
    rw [lookup,ih]
    by_cases x : j = k <;> by_cases h : i = r <;> simp [x,h]

def line (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) :=
  assign s z r R (List.finRange a)

theorem line_read (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K)
    (i j : Fin a) :
    get s (line s z r R).val i j =
      if i = r then R j else get s z i j := by simp [line,assign_read,List.mem_finRange]

end Write

end
end FastLDMI.TS2
