import FastLDMI.Execution.Number.Single
import FastLDMI.Execution.Number.Descending

/-!
# Scalar cursor loops

Each transition uses the result of a body derivation as the next input.
There is no list of keys or bound on the cost of that derivation in a rule.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

variable {B : Type} {m : ℕ}

/-- The terminal branch, or one increasing address followed by the suffix. -/
inductive Up (step : B → Fin m → Evaluation B → Prop) :
    ℕ → B → Evaluation B → Prop where
  | stop {i a} (h : m ≤ i) : Up step i a ⟨a,[.branch]⟩
  | next {i a} {b c : Evaluation B} (h : i < m)
      (take : step a ⟨i,h⟩ b) (tail : Up step (i+1) b.value c) :
      Up step i a ⟨c.value,[.branch,.fetch] ++ b.events ++ [.store,.index] ++ c.events⟩

/-- The counter starts at the extent. No reversal or complement is computed. -/
inductive Down (step : Fin m → B → Evaluation B → Prop) :
    ℕ → B → Evaluation B → Prop where
  | stop {a} : Down step 0 a ⟨a,[.branch]⟩
  | next {i a} {b c : Evaluation B} (h : i < m)
      (take : step ⟨i,h⟩ a b) (tail : Down step i b.value c) :
      Down step (i+1) a ⟨c.value,[.branch,.fetch] ++ b.events ++ [.store,.index] ++ c.events⟩

theorem up_sound (step : B → Fin m → Evaluation B) {i : ℕ} {a : B} {r : Evaluation B}
    (p : Up (fun x j y => y = step x j) i a r) :
    r = untilEnd step i a := by
  induction p with
  | stop h => rw [untilEnd,dif_neg (not_lt.mpr h)]
  | next h take _ ih =>
    rw [untilEnd,dif_pos h]
    rw [ih,take]

theorem up_total (step : B → Fin m → Evaluation B) (i : ℕ) (a : B) :
    Up (fun x j y => y = step x j) i a (untilEnd step i a) := by
  rw [untilEnd]
  split
  · exact .next ‹i < m› rfl (up_total step (i+1) _)
  · exact .stop (le_of_not_gt ‹¬i < m›)
termination_by m-i

theorem up_iff (step : B → Fin m → Evaluation B) (i : ℕ) (a : B) (r : Evaluation B) :
    Up (fun x j y => y = step x j) i a r ↔ r = untilEnd step i a := by
  exact ⟨up_sound step,fun e => e.symm ▸ up_total step i a⟩

theorem down_iff (step : Fin m → B → Evaluation B) (i : ℕ) (h : i ≤ m) (a : B)
    (r : Evaluation B) :
    Down (fun j x y => y = step j x) i a r ↔ r = countDown step i h a := by
  induction i generalizing a r with
  | zero =>
    constructor
    · intro u; cases u; rfl
    · rintro rfl; exact .stop
  | succ i ih =>
    rw [countDown]
    constructor
    · intro u
      cases u with
      | next _ take tail =>
        have e := (ih (by omega) _ _).mp tail
        rw [e,take]
    · rintro rfl
      exact .next h rfl ((ih (by omega) _ _).mpr rfl)

def ascend (init : Evaluation B → Prop) (step : B → Fin m → Evaluation B → Prop)
    (r : Evaluation B) : Prop :=
  ∃ p t, init p ∧ Up step 0 p.value t ∧
    r = ⟨t.value,p.events ++ [.load,.index,.store] ++ t.events⟩

def descend (init : Evaluation B → Prop) (step : Fin m → B → Evaluation B → Prop)
    (r : Evaluation B) : Prop :=
  ∃ p t, init p ∧ Down step m p.value t ∧
    r = ⟨t.value,p.events ++ [.load,.index,.store] ++ t.events⟩

theorem ascend_iff (p : Evaluation B) (step : B → Fin m → Evaluation B) (r : Evaluation B) :
    ascend (fun z => z = p) (fun a i v => v = step a i) r ↔
      r = numberForward p step := by
  rw [numberForward_single]
  simp [ascend,up_iff]

theorem descend_iff (p : Evaluation B) (step : Fin m → B → Evaluation B) (r : Evaluation B) :
    descend (fun z => z = p) (fun i a v => v = step i a) r ↔
      r = numberBackward p step := by
  rw [numberBackward_direct]
  simp [descend,down_iff step m le_rfl]

end FastLDMI.Audit.ScalarMachine
