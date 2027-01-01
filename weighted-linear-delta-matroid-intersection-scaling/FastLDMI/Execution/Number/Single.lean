import FastLDMI.Execution.Number.Slots

/-!
A single upward cursor suffices for forward scans and table writes. Only
the current index changes. The extent is a fixed upper bound.
-/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {B : Type} {m : ℕ}

def untilEnd (step : B → Fin m → Evaluation B) (i : ℕ) (a : B) : Evaluation B :=
  if h : i < m then
    let b := step a ⟨i,h⟩
    let c := untilEnd step (i+1) b.value
    ⟨c.value,[.branch,.fetch] ++ b.events ++ [.store,.index] ++ c.events⟩
  else
    ⟨a,[.branch]⟩
termination_by m - i

theorem untilEnd_eq (step : B → Fin m → Evaluation B)
    (n i : ℕ) (h : i+n = m) (a : B) :
    untilEnd step i a = countUp step n i h.le a := by
  induction n generalizing i a with
  | zero =>
    rw [untilEnd,dif_neg (by omega),countUp]
  | succ n ih =>
    rw [untilEnd,dif_pos (by omega),countUp]
    simp only [ih (i+1) (by omega)]

theorem numberForward_single (p : Evaluation B) (step : B → Fin m → Evaluation B) :
    numberForward p step =
      let z := untilEnd step 0 p.value
      ⟨z.value,p.events ++ [Event.load,Event.index,Event.store] ++ z.events⟩ := by
  rw [numberForward_direct,untilEnd_eq step m 0 (zero_add m)]

theorem numberFill_single (p : Fin m → Evaluation B) :
    numberFill p =
      letI := addressEq (numberRange m)
      let z := untilEnd (deposit p) 0 (fun _ => none)
      ⟨z.value,[Event.load,Event.index,Event.store] ++ z.events⟩ := by
  letI := addressEq (numberRange m)
  rw [untilEnd_eq (deposit p) m 0 (zero_add m)]
  rfl

end FastLDMI.Steps
