import FastLDMI.TS2.Cross.Blocks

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

def multiply (o : Local.Desk K) (z : State a K) (d : Fin n → Fin a)
    (t : Fin l → Fin n) (Z : Patch (Fin n) K l) (side : Bool) :
    Pulse (Matrix (Fin n) (Fin l) K) := do
  let A ← left z d t Z side
  let B ← right z d t Z side
  let β ← ref o.bank
  let R ← invoke (TimeSplit.run β A B)
  ref (Matrix.of R)

theorem multiply_ok (b : o.Valid mode a E) (v : Sound z d t π Z s h k w B f)
    (side : Bool) :
    (multiply o z d t Z side).Ensures (· = values z d t Z side) (100*E*(l+1)) := by
  obtain ⟨u,c⟩ := left_ok z d t Z side
  obtain ⟨y,g⟩ := right_ok z d t Z side
  obtain ⟨_,r,_⟩ := b.limit
  obtain ⟨i,j⟩ := v.width
  have m := b.wide n l l j (i.trans j) (i.trans j)
  have h := b.space
  have x := Nat.mul_le_mul_right l (show n ≤ E by omega)
  have q := Nat.mul_le_mul_right l (show l ≤ E by omega)
  simp only [multiply,Pulse.Ensures,bind_val,bind_time,u,y,ref_time,ref_val,
    invoke_time,TimeSplit.run_eq r.bank]
  exact ⟨rfl,by linarith only [c,g,m,h,x,q,i,j,Nat.zero_le a]⟩

def eval (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k i j : Fin n) (x : K) := do
  let y ← number z d Z k i j x
  let c ← response z d t π g Q Z k i j
  Pulse.join y c

theorem eval_val (v : Sound z d t π Z s h k w B f) (i j : Fin n) :
    (eval z d t π s.hub (catalog t π s.hub Z) Z k i j (avg z d t Z i j)).val =
      desired z d t Z k i j := by
  simp only [eval,bind_val,Pulse.join,number_val,response_val v,←desired_fst]

theorem eval_time (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k i j : Fin n) (x : K) :
    (eval z d t π g Q Z k i j x).time ≤ 116 := by
  have a := number_time z d Z k i j x
  have b := response_time z d t π g Q Z k i j
  simp only [eval,bind_time,Pulse.join]
  omega

end Cross

end
end FastLDMI.TS2
