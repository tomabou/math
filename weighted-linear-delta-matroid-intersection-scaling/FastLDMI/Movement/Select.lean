import FastLDMI.Movement.Limit

/-! # Choosing a closed procedure after the scalar comparison -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]
open Distance Numeric
variable [DecidableEq V]

variable [Fintype V]

def select {T W : Type} [DecidableEq W]
    (v : Axis V) (β : MM.Bank) (j : ℕ) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c u : ℤ) (x : Store V K) : Log V T W K (Pair V K) :=
  let g := run below (v.len,u)
  let a := run nonnegative u
  let r : Routine V T W K (ClosedCapsule.Output V K) :=
    if g.value then .short v β j mate owner F t c a.value x
    else .long v β j mate owner F t c u x
  let z := issue r
  ⟨discard z.value,
    basic ([.load] ++ g.events ++ [.branch] ++ a.events ++
      [.store,.load,.load,.load,.load,.load,.load,.load,.load,.load,.load,.jump]) ++
    z.path ++ basic [.jump,.load,.load,.load,.store,.store]⟩

theorem select_implements (v : Axis V) (β : MM.Bank) (j : ℕ) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :
    let y := select (T:=T) (W:=W) v β j mate owner F t c u x
    let z := Epoch.select v β (Nat.succ_pos j) mate owner F t c u x
    y.value = strip z.value ∧ y.bill = 28+z.cost+6 := by
  dsimp only
  rw [← ClosedCapsule.select_eq]
  obtain ⟨a,b⟩ := below_exact v.len u
  obtain ⟨d,e⟩ := nonnegative_exact u
  simp only [select,Log.bill,units_append,units_basic,issue,units_call,
    List.length_append,List.length_cons,List.length_nil,a,b,d,e]
  rw [ClosedCapsule.select]
  by_cases h : u ≤ (v.len+1 : ℕ)
  · rw [if_pos (decide_eq_true h),if_pos h]
    exact ⟨rfl,rfl⟩
  rw [if_neg (mt of_decide_eq_true h),if_neg h]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Movement
