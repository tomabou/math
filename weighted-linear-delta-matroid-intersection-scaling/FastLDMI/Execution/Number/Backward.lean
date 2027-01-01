import FastLDMI.Execution.Number.Forward

/-! A descending cursor visits key i.rev on iteration i. The list reversal appears only in the proof that the accumulator and charged order match the right fold. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

open Scan.Machine.Code (rounds)

def numberBackward (p : Evaluation B) (step : Fin m → B → Evaluation B) : Evaluation B :=
  accumulate (numberRange m) p (fun y i => step i.rev y)

theorem number_backward_cost (g : Fin m → B → B) (c : Fin m → B → ℕ)
    (y : B) (l : List (Fin m)) :
    4 + rounds (flip g) (flip c) y l.reverse = Code.backwardTime g c y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,number_rounds_append,List.foldl_reverse,Code.backwardTime,
      rounds,rounds,← ih]
    rw [Nat.add_zero,← Nat.add_assoc]
    rfl

theorem number_rounds_rev (g : B → Fin m → B) (c : B → Fin m → ℕ)
    (y : B) (l : List (Fin m)) :
    rounds g c y (l.map Fin.rev) =
      rounds (fun b i => g b i.rev) (fun b i => c b i.rev) y l := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,rounds,ih,rounds]

theorem numberBackward_exact {p : Evaluation B} {a : B}
    {step : Fin m → B → Evaluation B} {g : Fin m → B → B} {c : Fin m → B → ℕ}
    (h : p.Emits a n) (e : ∀ i y, (step i y).Emits (g i y) (c i y)) :
    (numberBackward p step).Emits ((List.finRange m).foldr g a)
      (n + Code.backwardTime g c a (List.finRange m)) := by
  have val : (List.finRange m).foldr g a =
      (List.finRange m).foldl (fun y i => g i.rev y) a := by
    have a₀ := List.foldl_reverse (f:=flip g) (b:=a) (l:=List.finRange m)
    rw [List.finRange_reverse,List.foldl_map] at a₀
    exact a₀.symm
  rw [val,← number_backward_cost,List.finRange_reverse,number_rounds_rev,← Nat.add_assoc]
  exact h.accumulate (fun y i => e i.rev y)

end FastLDMI.Steps
