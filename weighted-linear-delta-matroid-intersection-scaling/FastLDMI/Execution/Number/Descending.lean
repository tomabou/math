import FastLDMI.Execution.Number.Ascending

/-! The backward scan can count the remaining keys down to zero. Neither reversal nor computing a complement for each index is needed by this implementation. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

def countDown (step : Fin m → B → Evaluation B) :
    (n : ℕ) → n ≤ m → B → Evaluation B
  | 0, _, a => ⟨a,[.branch]⟩
  | n+1, h, a =>
    let b := step ⟨n,h⟩ a
    let c := countDown step n (by omega) b.value
    ⟨c.value,[.branch,.fetch] ++ b.events ++ [.store,.index] ++ c.events⟩

theorem countDown_walk (step : Fin m → B → Evaluation B)
    (n : ℕ) (h : n ≤ m) (a : B) :
    countDown step n h a =
      walk (fun y j => step (Fin.castLE h j) y) a (List.finRange n).reverse := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [countDown,List.finRange_succ_last,List.reverse_append,List.reverse_singleton,
        List.singleton_append,←List.map_reverse,walk,number_walk_map,ih]
    rfl

theorem countDown_exact (step : Fin m → B → Evaluation B) (a : B) :
    countDown step m le_rfl a =
      walk (fun y i => step i.rev y) a (numberRange m).indices := by
  rw [countDown_walk,List.finRange_reverse,number_walk_map]
  rfl

theorem numberBackward_direct (p : Evaluation B) (step : Fin m → B → Evaluation B) :
    numberBackward p step =
      let z := countDown step m le_rfl p.value
      ⟨z.value,p.events ++ [Event.load,Event.index,Event.store] ++ z.events⟩ := by
  rw [countDown_exact]
  rfl

end FastLDMI.Steps
