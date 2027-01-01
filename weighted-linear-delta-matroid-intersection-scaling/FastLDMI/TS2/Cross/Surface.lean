import FastLDMI.TS2.Cross.Multiply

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

def chart (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (k : Fin n) (side : Bool) (r : Fin l) (i : Fin n) :=
  if side then desired z d t Z k (t r) i else desired z d t Z k i (t r)

def entryAt (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k : Fin n) (side : Bool)
    (A : Matrix (Fin n) (Fin l) K) (r : Fin l) (i : Fin n) := do
  let u ← read t r
  let y ← cell A i r
  test side (fun _ => eval z d t π g Q Z k u i y)
    (fun _ => eval z d t π g Q Z k i u y)

theorem entryAt_val (v : Sound z d t π Z s h k w B f) (side : Bool) (r : Fin l) (i : Fin n) :
    (entryAt z d t π s.hub (catalog t π s.hub Z) Z k side
      (values z d t Z side) r i).val = chart z d t Z k side r i := by
  cases side
  · simp only [entryAt,bind_val,Pulse.read,cell_val,test_val,Bool.false_eq_true,
      if_false,values_col,eval_val v,chart]
  simp only [entryAt,bind_val,Pulse.read,cell_val,test_val,if_true,values_row,eval_val v,chart]

theorem entryAt_time (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k : Fin n) (side : Bool)
    (A : Matrix (Fin n) (Fin l) K) (r : Fin l) (i : Fin n) :
    (entryAt z d t π g Q Z k side A r i).time ≤ 130 := by
  have b := eval_time z d t π g Q Z k (t r) i (A i r)
  have c := eval_time z d t π g Q Z k i (t r) (A i r)
  simp only [entryAt,bind_time,bind_val,Pulse.read,cell_val,cell_time,test_time]
  split <;> omega

def draw (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k : Fin n) (side : Bool)
    (A : Matrix (Fin n) (Fin l) K) :=
  tab (Strip.fin l) fun r =>
    tab (Strip.fin n) (entryAt z d t π g Q Z k side A r)

theorem draw_ok (v : Sound z d t π Z s h k w B f) (side : Bool) :
    (draw z d t π s.hub (catalog t π s.hub Z) Z k side (values z d t Z side)).Ensures
      (· = chart z d t Z k side) (4+l*(8+n*134)) := by
  constructor
  · exact funext fun r => funext (entryAt_val v side r)
  refine (tab_le _ (n:=4+n*134) ?_).trans ?_
  · intro r
    refine (tab_le _ (n:=130) (fun i => entryAt_time _ _ _ _ _ _ _ _ _ _ r i)).trans ?_
    rw [Strip.fin_len]
  rw [Strip.fin_len]
  linarith

end Cross

end
end FastLDMI.TS2
