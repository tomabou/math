import FastLDMI.TS2.Transfer.Twins

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype I] [DecidableEq I] {s : Slots V} {B : Matrix V V K}
    {h : V → V} {f r : V → K} {D E : Finset V} {u : Axis V} {p : Strip.Rig I (V ⊕ V)}
    {m n k l N : ℕ} {β : MM.Bank}

def register (h : V → V) (D : Finset (V ⊕ V)) (i : V) (a : V → V) := do
  let j ← ref (inr i : V ⊕ V)
  let x ← bit D j
  test x (fun _ => do
    let k ← read h i
    put a k i) (fun _ => ref a)

def locate (h : V → V) (D : Finset (V ⊕ V)) (a : V → V) (J : List V) :=
  roll J ref a (register h D)

variable {Z : Finset (V ⊕ V)} {j : V} {W : V → Finset V}

theorem locate_val (v : Port.Distinct h Z.toRight) (a : V → V) (e : inr j ∈ Z)
    {J : List V} (b : j ∈ J) : (locate h Z a J).val (h j) = j := by
  induction J with
  | nil => simp at b
  | cons i J ih =>
    change (register h Z i (locate h Z a J).val).val (h j) = _
    simp only [register,bind_val,ref_val,test_val,bit,decide_eq_true_eq,Pulse.read,Pulse.put]
    by_cases t : j = i
    · subst i
      rw [if_pos e,Function.update_self]
    have y := ih ((List.mem_cons.mp b).resolve_left t)
    split
    next s =>
      rw [Function.update_of_ne (fun n => t ((Port.distinct_iff.mp v).1
        (mem_toRight.mpr e) (mem_toRight.mpr s) n))]
      exact y
    exact y

theorem locate_time (h : V → V) (Z : Finset (V ⊕ V)) (a : V → V) (J : List V) :
    (locate h Z a J).time ≤ 3 + J.length*23 := by
  apply roll_le J (n := 1) (m := 16) _ _ (fun _ => le_rfl)
  intro i b
  simp only [register,bind_time,ref_time,test_time,bit,Pulse.read,Pulse.put]
  split <;> decide

def select (h : V → V) (W : V → Finset V) (Z : Finset (V ⊕ V)) (a : V → V) (i : V) := do
  let g ← read h i
  let j ← read a g
  let k ← ref (inr j : V ⊕ V)
  let b ← bit Z k
  test b (fun _ => do
    let s ← read W j
    bit s i) (fun _ => ref false)

theorem select_time (h : V → V) (W : V → Finset V) (Z : Finset (V ⊕ V)) (a : V → V) (i : V) :
    (select h W Z a i).time ≤ 23 := by
  simp only [select,bind_time,ref_time,test_time,bit,Pulse.read]
  split <;> decide


end
end FastLDMI.TS2.Transfer
