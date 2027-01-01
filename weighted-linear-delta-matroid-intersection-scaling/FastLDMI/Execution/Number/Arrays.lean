import FastLDMI.Execution.Number.Atom

/-! The finite range has the runtime extent in the instruction. The numerical machine uses the same cell writer and loop cursor as the other finite array languages. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

def numberRange (m : ℕ) : LDMI.Axis (Fin m) := .fin m ⟨0,0,0,0⟩

theorem number_visits (c : Fin m → ℕ) :
    4 + Scan.Machine.Code.visits c (numberRange m).indices = Code.visits m c := by
  have e (l : List (Fin m)) :
      Scan.Machine.Code.visits c l = (l.map (fun i => c i + 4)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [Scan.Machine.Code.visits,List.map_cons,List.sum_cons,ih]
  rw [e]
  rfl

def numberTable (p : Fin m → Evaluation B) : Evaluation (Fin m → B) :=
  array (numberRange m) p

def numberMask (p : Fin m → Evaluation Bool) : Evaluation (Mask m) :=
  bitmap (numberRange m) p

theorem numberTable_exact {p : Fin m → Evaluation B} {g : Fin m → B} {c : Fin m → ℕ}
    (h : ∀ i, (p i).Emits (g i) (c i)) :
    (numberTable p).Emits g (Code.visits m c) := by
  rw [← number_visits]
  exact array_exact _ h

theorem numberMask_exact {p : Fin m → Evaluation Bool} {g : Fin m → Bool} {c : Fin m → ℕ}
    (h : ∀ i, (p i).Emits (g i) (c i)) :
    (numberMask p).Emits (Finset.univ.filter (fun i => g i)) (Code.visits m c) := by
  rw [← number_visits]
  exact bitmap_exact _ h

theorem numberMask_view (p : Fin m → Evaluation Bool) :
    (numberRange m).encode (numberMask p).value = (numberTable p).value ∧
      (numberMask p).events = (numberTable p).events :=
  bitmap_view (numberRange m) p

theorem number_write_once (i : Fin m) : (numberRange m).indices.count i = 1 :=
  unique_write (numberRange m) i

end FastLDMI.Steps
