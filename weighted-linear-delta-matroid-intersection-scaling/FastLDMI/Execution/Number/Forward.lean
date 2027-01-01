import FastLDMI.Execution.Number.Arrays

/-! The initializer is evaluated once. A forward scan reads its next argument from the result of the preceding step. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

open Scan.Machine.Code (rounds)

def numberForward (p : Evaluation B) (step : B → Fin m → Evaluation B) : Evaluation B :=
  accumulate (numberRange m) p step

theorem number_forward_cost (g : B → Fin m → B) (c : B → Fin m → ℕ)
    (y : B) (l : List (Fin m)) :
    4 + rounds g c y l = Code.forwardTime g c y l := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    rw [rounds,Code.forwardTime,← ih]
    omega

theorem numberForward_exact {p : Evaluation B} {a : B}
    {step : B → Fin m → Evaluation B} {g : B → Fin m → B} {c : B → Fin m → ℕ}
    (h : p.Emits a n) (e : ∀ y i, (step y i).Emits (g y i) (c y i)) :
    (numberForward p step).Emits ((List.finRange m).foldl g a)
      (n + Code.forwardTime g c a (List.finRange m)) := by
  rw [← number_forward_cost,← Nat.add_assoc]
  exact h.accumulate e

theorem number_rounds_append (g : B → Fin m → B) (c : B → Fin m → ℕ)
    (y : B) (l r : List (Fin m)) :
    rounds g c y (l ++ r) = rounds g c y l + rounds g c (l.foldl g y) r := by
  induction l generalizing y with
  | nil => simp [rounds]
  | cons i l ih =>
    rw [List.cons_append,rounds,ih,rounds,List.foldl_cons]
    omega

end FastLDMI.Steps
