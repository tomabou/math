import FastLDMI.Audit.OverlaySteps.Repair

/-! Both persistent matrix updates on their physical inputs. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

local notation "W" => V T I R
local notation "J" => direct W
local notation "E" => border W K
local notation "D" => remove W K

def startInsert (x : (E).rep) (h : Work W K) : Log (Overlay W K) :=
  execute z K (b := fun p : BorderInput W K => p.1) (s := insDirty K)
    (val := fun p => pivot (bordered K p) p.2.2.1 p.2.2.2.1)
    ((Realize.input z K E).fst.cap (m := 100) (of_decide_eq_true rfl))
    (Realize.insertMark z K) ((Realize.insert z K).cap (m := 32000) (of_decide_eq_true rfl))
    x h

def startDelete (x : (D).rep) (h : Work W K) : Log (Overlay W K) :=
  execute z K (b := fun p : DeleteInput W K => p.1) (s := delDirty K)
    (val := fun p => strip p.1 p.2.1 p.2.2)
    ((Realize.input z K D).fst.cap (m := 100) (of_decide_eq_true rfl))
    (Realize.deleteMark z K) (Realize.delete z K) x h

theorem insert_exact (x : (E).rep) (h : Work W K)
    (live : ∀ i, x.1.stamp i ≤ x.1.clock) :
    let p := (E).view x
    (startInsert z K x h).value.Represents
      (insertPair p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∧
    (startInsert z K x h).time = (insertMatrix z K).time p := by
  have w := execute_exact z K (b := fun p : BorderInput W K => p.1) (s := insDirty K)
    (val := fun p => pivot (bordered K p) p.2.2.1 p.2.2.2.1)
    ((Realize.input z K E).fst.cap (m := 100) (of_decide_eq_true rfl))
    (Realize.insertMark z K) ((Realize.insert z K).cap (m := 32000) (of_decide_eq_true rfl))
    x h live
  refine ⟨?_,w.2⟩
  rw [←ins_rows]
  exact w.1

theorem delete_exact (x : (D).rep) (h : Work W K)
    (live : ∀ i, x.1.stamp i ≤ x.1.clock) :
    let p := (D).view x
    (startDelete z K x h).value.Represents (strip p.1 p.2.1 p.2.2) ∧
    (startDelete z K x h).time = (stripMatrix z K).time p := by
  have w := execute_exact z K (b := fun p : DeleteInput W K => p.1) (s := delDirty K)
    (val := fun p => strip p.1 p.2.1 p.2.2)
    ((Realize.input z K D).fst.cap (m := 100) (of_decide_eq_true rfl))
    (Realize.deleteMark z K) (Realize.delete z K) x h live
  refine ⟨?_,w.2⟩
  rw [←strip_rows]
  exact w.1

end
end FastLDMI.Audit.OverlaySteps
