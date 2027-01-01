import FastLDMI.TS2.Physical.State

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

abbrev Value (K : Type) := K × Bool

def atCell (z : State a K) (i j : Fin a) := (z.grade i j,z.pick i j)

def get (s : Bool) (z : State a K) (i j : Fin a) :=
  if s then atCell z i j else atCell z j i

def store (z : State a K) (i j : Fin a) (v : Value K) := do
  let u ← read z.grade i
  let b ← Pulse.fst v
  let r ← put u j b
  let G ← put (fun i => z.grade i) i r
  let p ← read z.pick i
  let w ← Pulse.snd v
  let q ← put p j w
  let W ← put z.pick i q
  let h ← ref z.height
  ref (State.mk (Matrix.of G) h W)

def write (s : Bool) (z : State a K) (i j : Fin a) (v : Value K) :=
  test s (fun _ => store z i j v) (fun _ => store z j i v)

theorem write_time (s : Bool) (z : State a K) (i j : Fin a) (v : Value K) :
    (write s z i j v).time ≤ 45 := by
  cases s <;> exact Nat.le_of_ble_eq_true rfl

theorem write_age (s : Bool) (z : State a K) (i j : Fin a) (v : Value K) :
    (write s z i j v).val.height = z.height := by cases s <;> rfl

theorem lookup (s : Bool) (z : State a K) (i j : Fin a) (v : Value K) (b c : Fin a) :
    get s (write s z i j v).val b c = if b = i ∧ c = j then v else get s z b c := by
  cases s <;> by_cases h : b = i <;> by_cases k : c = j <;>
    simp [get,atCell,write,test_val,store,bind_val,ref_val,Pulse.fst,Pulse.snd,
      Pulse.read,Pulse.put,h,k]

end Write

end
end FastLDMI.TS2
