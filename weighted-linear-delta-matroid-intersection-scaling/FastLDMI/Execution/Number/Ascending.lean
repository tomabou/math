import FastLDMI.Execution.Number.Backward

/-! A finite interval can be visited with a pair of scalar counters. The result and the complete list of events agree with the indexed walk. No work list of addresses is required. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

theorem number_walk_map {V W : Type} (step : B → W → Evaluation B)
    (f : V → W) (a : B) (l : List V) :
    walk step a (l.map f) = walk (fun y i => step y (f i)) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,walk,walk,ih]

def countUp (step : B → Fin m → Evaluation B) :
    (n i : ℕ) → i+n ≤ m → B → Evaluation B
  | 0, _, _, a => ⟨a,[.branch]⟩
  | n+1, i, h, a =>
    let b := step a ⟨i,by omega⟩
    let c := countUp step n (i+1) (by omega) b.value
    ⟨c.value,[.branch,.fetch] ++ b.events ++ [.store,.index] ++ c.events⟩

theorem countUp_walk (step : B → Fin m → Evaluation B) (n i : ℕ)
    (h : i+n ≤ m) (a : B) :
    countUp step n i h a =
      walk (fun y j => step y ⟨i + j.val,by omega⟩) a (List.finRange n) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [countUp,List.finRange_succ,walk,number_walk_map,ih]
    have e : (fun y j => step y (⟨i+1+j.val,by omega⟩ : Fin m)) =
        (fun y (j : Fin n) => step y ⟨i+j.succ.val,by omega⟩) := by
      funext y j
      exact congrArg (step y) (Fin.ext (by simp only [Fin.val_succ];omega))
    rw [e]
    rfl

theorem countUp_exact (step : B → Fin m → Evaluation B) (a : B) :
    countUp step m 0 (by omega) a = walk step a (numberRange m).indices := by
  rw [countUp_walk]
  have e : (fun y (j : Fin m) => step y (⟨0+j.val,by omega⟩ : Fin m)) = step := by
    funext y j
    exact congrArg (step y) (Fin.ext (Nat.zero_add _))
  rw [e]
  rfl

theorem numberForward_direct (p : Evaluation B) (step : B → Fin m → Evaluation B) :
    numberForward p step =
      let z := countUp step m 0 (by omega) p.value
      ⟨z.value,p.events ++ [Event.load,Event.index,Event.store] ++ z.events⟩ := by
  rw [countUp_exact]
  rfl

end FastLDMI.Steps
