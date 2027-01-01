import FastLDMI.TS2.Write.Line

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

def coefficient (s : Bool) (z : State a K) (r j : Fin a) :=
  test s (fun _ => cell z.grade r j) (fun _ => cell z.grade j r)

theorem coefficient_val (s : Bool) (z : State a K) (r j : Fin a) :
    (coefficient s z r j).val = (get s z r j).1 := by cases s <;> rfl

theorem coefficient_time (s : Bool) (z : State a K) (r j : Fin a) :
    (coefficient s z r j).time = 9 := by cases s <;> rfl

def diff (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) :=
  fun j => (R j).1 - (get s z r j).1

def delta (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) :=
  tab (Strip.fin a) fun j => do
    let v ← read R j
    let y ← Pulse.fst v
    let t ← coefficient s z r j
    Pulse.fsub y t

theorem delta_ok (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) :
    (delta s z r R).Ensures (· = diff s z r R) (4+a*24) := by
  constructor
  · ext j
    simp only [delta,tab_val,bind_val,diff,Pulse.read,Pulse.fst,coefficient_val,Pulse.fsub]
  refine (tab_le _ (n:=20) ?_).trans (by rw [Strip.fin_len])
  intro j
  simp only [bind_time,Pulse.read,Pulse.fst,coefficient_time,Pulse.fsub]
  exact le_rfl

def unit (K : Type) [Field K] (r : Fin a) :=
  tab (Strip.fin a) fun j => do
    let b ← Pulse.equal (Strip.fin a) j r
    test b (fun _ => ref (1:K)) (fun _ => ref 0)

theorem unit_ok (K : Type) [Field K] (r : Fin a) :
    (unit K r).Ensures (· = Star.unitVec K r) (4+a*11) := by
  constructor
  · ext i
    simp [unit,tab_val,bind_val,Pulse.equal,test_val,Star.unitVec,Pi.single_apply]
  refine (tab_le _ (n:=7) ?_).trans (by rw [Strip.fin_len])
  intro j
  simp only [bind_time,Pulse.equal,test_time,ref_time,ite_self]
  exact le_rfl

end Write

end
end FastLDMI.TS2
