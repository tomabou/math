import FastLDMI.Execution.Observation

/-! # Separating the four classes of charges on the actual execution -/

namespace FastLDMI.Operational.Transcript
open Scaling.DigitSteps

variable {X S : Type} {m : ℕ} {p : Scaling.Routines X S m}

/-- The four mutually exclusive cases of a body entry. -/
def reduction : Whole.Event p → Option LDMI.Event
  | .reduction e => some e
  | .scaling _ => none

def primitive : Whole.Event p → Option Op
  | .scaling (.unit e) => some e
  | _ => none

def initial : Whole.Event p → Option ℕ
  | .scaling (.first _ _ n _) => some n
  | _ => none

def later : Whole.Event p → Option ℕ
  | .scaling (.next _ _ n _) => some n
  | _ => none

theorem body_cost (l : Whole.Tape p) :
    Whole.ticks l = (l.filterMap reduction).length + (l.filterMap primitive).length +
      (l.filterMap initial).sum + (l.filterMap later).sum := by
  induction l with
  | nil => rfl
  | cons a t h =>
    change a.cost + Whole.ticks t = _
    rw [h]
    cases a with
    | reduction e =>
      simp only [List.filterMap_cons,reduction,primitive,initial,later,Whole.Event.cost,
        List.length_cons]
      omega
    | scaling b =>
      cases b <;> simp only [List.filterMap_cons,reduction,primitive,initial,later,
        Whole.Event.cost,Block.cost,List.length_cons,List.sum_cons] <;> omega

theorem charge (l : Transcript p) :
    l.cost = l.setup.length + ((l.tape.filterMap reduction).length +
      (l.tape.filterMap primitive).length + (l.tape.filterMap initial).sum +
      (l.tape.filterMap later).sum) := by
  rw [cost,body_cost]

/-- A call in the record is included at its full cost, even if it occurs
after an unsuccessful test or if the final answer is infeasibility. -/
theorem entry_bound {l : Transcript p} {e : Whole.Event p} (w : e ∈ l.tape) :
    l.setup.length + e.cost ≤ l.cost :=
  Nat.add_le_add_left (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem w)) _

end FastLDMI.Operational.Transcript

