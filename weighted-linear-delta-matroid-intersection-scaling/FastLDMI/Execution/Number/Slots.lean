import FastLDMI.Execution.Number.Ascending

/-! A fresh table consists of slots filled by counting up. Mask membership can use the very same indexed cell and fetch event as a table read. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

def numberFill (p : Fin m → Evaluation B) : Evaluation (Fin m → Option B) :=
  letI := addressEq (numberRange m)
  let z := countUp (deposit p) m 0 (by omega) (fun _ => none)
  ⟨z.value,[Event.load,Event.index,Event.store] ++ z.events⟩

theorem numberFill_eq (p : Fin m → Evaluation B) :
    numberFill p = populate (numberRange m) p := by
  unfold numberFill
  rw [countUp_exact]
  rfl

theorem numberFill_view (p : Fin m → Evaluation B) :
    (numberTable p).events = (numberFill p).events ∧
      ∀ i, (numberFill p).value i = some ((numberTable p).value i) := by
  rw [numberFill_eq]
  refine ⟨rfl,fun i => ?_⟩
  exact (Option.some_get (written (numberRange m) p i)).symm

theorem numberMask_fetch (p : Fin m → Evaluation Bool) (i : Fin m) :
    numberAtom .test ((numberMask p).value,i) =
      numberAtom .read ((numberTable p).value,i) := by
  rw [← (numberMask_view p).1]
  rfl

theorem numberMask_slots (p : Fin m → Evaluation Bool) :
    (numberMask p).events = (numberFill p).events ∧
      ∀ i, (numberFill p).value i =
        some (numberAtom .test ((numberMask p).value,i)).value := by
  refine ⟨(numberMask_view p).2.trans (numberFill_view p).1,fun i => ?_⟩
  rw [numberMask_fetch]
  exact (numberFill_view p).2 i

end FastLDMI.Steps
