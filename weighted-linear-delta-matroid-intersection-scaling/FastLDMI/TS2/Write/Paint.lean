import FastLDMI.TS2.Write.Emit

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

def sample (z : State a K) (i j : Fin a) := do
  let x ← cell z.grade i j
  let w ← read z.pick i
  let b ← read w j
  Pulse.join x b

def copy (s : Bool) (z : State a K) (r : Fin a) :=
  tab (Strip.fin a) fun j => test s (fun _ => sample z r j) (fun _ => sample z j r)

theorem copy_ok (s : Bool) (z : State a K) (r : Fin a) :
    (copy s z r).Ensures (· = get s z r) (4+a*26) := by
  constructor
  · cases s <;> rfl
  refine (tab_le _ (n:=22) ?_).trans (by rw [Strip.fin_len])
  intro j
  cases s <;> exact le_rfl

def color (d : Fin n → Fin a) (U : Fin n → Value K) (i : Fin n) (R : Fin a → Value K) := do
  let j ← read d i
  let v ← read U i
  put R j v

def paint (d : Fin n → Fin a) (U : Fin n → Value K) (R : Fin a → Value K)
    (L : List (Fin n)) := roll L ref R (color d U)

theorem paint_time (d : Fin n → Fin a) (U : Fin n → Value K) (R : Fin a → Value K) :
    (paint d U R (List.finRange n)).time ≤ 3+n*19 := by
  refine (roll_le _ _ _ (n:=1) (m:=12) (fun _ => le_rfl) (fun _ _ => le_rfl)).trans ?_
  rw [List.length_finRange]

theorem paint_on {d : Fin n → Fin a} (v : Function.Injective d)
    (U : Fin n → Value K) (R : Fin a → Value K)
    {L : List (Fin n)} {i : Fin n} (b : i ∈ L) :
    (paint d U R L).val (d i) = U i := by
  induction L with
  | nil => simp at b
  | cons j L ih =>
    change Function.update (paint d U R L).val (d j) (U j) (d i) = _
    by_cases t : i = j
    · rw [t,Function.update_self]
    rw [Function.update_of_ne (v.ne t)]
    exact ih ((List.mem_cons.mp b).resolve_left t)

theorem paint_off {d : Fin n → Fin a} (U : Fin n → Value K) (R : Fin a → Value K)
    (L : List (Fin n)) (j : Fin a) (b : ∀ i, d i ≠ j) :
    (paint d U R L).val j = R j := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change Function.update (paint d U R L).val (d i) (U i) j = _
    rw [Function.update_of_ne (b i).symm]
    exact ih

end Write

end
end FastLDMI.TS2
