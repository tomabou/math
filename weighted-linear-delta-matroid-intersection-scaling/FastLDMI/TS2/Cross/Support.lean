import FastLDMI.TS2.Cross.Pick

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

def bit (z : State a K) (d : Fin n → Fin a) (i j : Fin n) := do
  let r ← read d i
  let c ← read d j
  let b ← read z.pick r
  read b c

def retained (z : State a K) (d : Fin n → Fin a) (Z : Patch (Fin n) K l) (i j : Fin n) := do
  let a ← Pulse.bit Z.active i
  test a (fun _ => ref false) (fun _ => bit z d i j)

theorem retained_val (z : State a K) (d : Fin n → Fin a)
    (Z : Patch (Fin n) K l) (i j : Fin n) :
    (retained z d Z i j).val = true ↔ i ∉ Z.active ∧ slot z d i j = true := by
  by_cases b : i ∈ Z.active <;>
    simp [retained,bind_val,Pulse.bit,bit,test_val,b,slot,Pulse.read]

theorem retained_time (z : State a K) (d : Fin n → Fin a)
    (Z : Patch (Fin n) K l) (i j : Fin n) : (retained z d Z i j).time ≤ 21 := by
  simp only [retained,bind_time,Pulse.bit,bit,test_time,ref_time,Pulse.read]
  split <;> omega

def located (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (j : Fin n) (r : Option (Fin l)) :=
  Pulse.cases r (fun _ => ref false) fun k => do
    let i ← read t k
    bit z d i j

theorem located_val (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (j : Fin n) (r : Option (Fin l)) :
    (located z d t j r).val = true ↔ ∃ u, r = some u ∧ slot z d (t u) j = true := by
  cases r
  · simp [located,Pulse.cases,ref_val]
  simp [located,Pulse.cases,slot,bit,bind_val,Pulse.read]

theorem located_time (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (j : Fin n) (r : Option (Fin l)) : (located z d t j r).time ≤ 22 := by
  cases r <;> exact Nat.le_of_ble_eq_true rfl

def foundAt (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (π : Fin n → Fin l)
    (g : Fin n → Fin n) (Q : Tables n l) (i j : Fin n) := do
  let r ← read g j
  let y ← read π r
  let u ← read Q i
  let v ← read u y
  located z d t j v

theorem foundAt_time (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l) (i j : Fin n) :
    (foundAt z d t π g Q i j).time ≤ 38 := by
  simp only [foundAt,bind_time,bind_val,Pulse.read]
  have u := located_time z d t j (Q i (π (g j)))
  omega

end Cross

end
end FastLDMI.TS2
