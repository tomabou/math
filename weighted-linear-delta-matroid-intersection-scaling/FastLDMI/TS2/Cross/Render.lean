import FastLDMI.TS2.Cross.Surface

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

def panel (o : Local.Desk K) (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k : Fin n) (side : Bool) := do
  let Y ← multiply o z d t Z side
  draw z d t π g Q Z k side Y

theorem panel_ok (b : o.Valid mode a E) (v : Sound z d t π Z s h k w B f) (side : Bool) :
    (panel o z d t π s.hub (catalog t π s.hub Z) Z k side).Ensures
      (· = chart z d t Z k side) (300*E*(l+1)) := by
  obtain ⟨y,t⟩ := multiply_ok b v side
  obtain ⟨i,j⟩ := v.width
  have x := Nat.mul_le_mul_right l (show n ≤ E from j.trans ((Nat.le_add_right a 2).trans b.space))
  unfold panel
  apply Pulse.Ensures.mono (Pulse.fixed y t (draw_ok v side))
  linarith only [x,b.space,i,j,Nat.zero_le n,Nat.zero_le (E*l)]

def priorities (Z : Patch (Fin n) K l) (k : Fin n) :=
  tab (Strip.fin n) fun i => do
    let b ← Pulse.equal (Strip.fin n) i k
    test b (fun _ => ref 0) (fun _ => read Z.priority i)

theorem priorities_ok (Z : Patch (Fin n) K l) (k : Fin n) :
    (priorities Z k).Ensures (· = age Z k) (4+n*13) := by
  constructor
  · ext i
    simp only [priorities,tab_val,bind_val,Pulse.equal,test_val,ref_val,Pulse.read,
      decide_eq_true_eq,age]
  refine (tab_le _ (n:=9) ?_).trans ?_
  · intro i
    simp only [bind_time,Pulse.equal,Pulse.read,test_time,ref_time]
    split <;> omega
  rw [Strip.fin_len]

def render (o : Local.Desk K) (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Z : Patch (Fin n) K l) (k : Fin n) := do
  let Q ← prepare t π g Z
  let R ← panel o z d t π g Q Z k true
  let C ← panel o z d t π g Q Z k false
  let P ← priorities Z k
  ref (Write.Grid.mk R C P)

end Cross

end
end FastLDMI.TS2
