import FastLDMI.Audit.ScalarMachine.Atom
import FastLDMI.Audit.ScalarMachine.Cursor

/-!
# Fresh numerical arrays with arbitrary old contents

A cell step executes the body and defines the replacement at exactly
one address. The enclosing `Up.next` supplies its store and advances the
cursor. The frame assertion for all other slots is a postcondition.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

abbrev Region (m : ℕ) (B : Type) := Fin m → Option B
variable {m : ℕ} {B : Type}

/-- One assigned slot and the frame property of this assignment. -/
def put (body : Fin m → Evaluation B → Prop) (old : Region m B) (i : Fin m)
    (r : Evaluation (Region m B)) : Prop :=
  ∃ v, body i v ∧ r.events = v.events ∧ r.value i = some v.value ∧
    ∀ j : Fin m, j ≠ i → r.value j = old j

/-- Reservation is independent of the original contents. No initialization
rule, clearing loop, or read from the destination is required. -/
def fill (body : Fin m → Evaluation B → Prop) (old : Region m B)
    (r : Evaluation (Region m B)) : Prop :=
  ∃ t, Up (put body) 0 old t ∧
    r = ⟨t.value,[.load,.index,.store] ++ t.events⟩

theorem put_exact (p : Fin m → Evaluation B) :
    put (fun i v => v = p i) = fun old i r => r = deposit p old i := by
  funext old i r
  apply propext
  constructor
  · rintro ⟨v,rfl,e,w,j⟩
    refine obs_ext ?_ e
    funext k
    by_cases h : k = i
    · subst k; simpa [deposit] using w
    simpa [deposit,h] using j k h
  · rintro rfl
    refine ⟨_,rfl,rfl,?_,?_⟩
    · simp [deposit]
    · intro j h
      simp [deposit,h]

theorem walk_cell (p : Fin m → Evaluation B) (old : Region m B) (l : List (Fin m))
    (i : Fin m) :
    (walk (deposit p) old l).value i =
      if i ∈ l then some (p i).value else old i := by
  have h (a : Region m B) (j : Fin m) :
      (deposit p a j).Emits (store (fun k => (p k).value) a j) (p j).events.length :=
    ⟨rfl,rfl⟩
  rw [(walk_exact (t:=fun _ j => (p j).events.length) h old l).1]
  exact fills _ _ _ _

theorem walk_events (p : Fin m → Evaluation B) (l : List (Fin m)) (a b : Region m B) :
    (walk (deposit p) a l).events = (walk (deposit p) b l).events := by
  induction l generalizing a b with
  | nil => rfl
  | cons i l ih =>
    rw [walk,walk]
    dsimp only [deposit]
    rw [ih _ (Function.update b i (some (p i).value))]

theorem overwrite (p : Fin m → Evaluation B) (old : Region m B) :
    untilEnd (deposit p) 0 old = untilEnd (deposit p) 0 (fun _ => none) := by
  rw [untilEnd_eq (deposit p) m 0 (zero_add m),
    untilEnd_eq (deposit p) m 0 (zero_add m),countUp_exact,countUp_exact]
  apply obs_ext _ (walk_events p _ _ _)
  funext i
  rw [walk_cell,walk_cell,if_pos ((numberRange m).contains i),
    if_pos ((numberRange m).contains i)]

/-- Every choice of initial contents gives the exact same populated cells
and complete event list as the original execution. -/
theorem fill_iff (p : Fin m → Evaluation B) (old : Region m B) (r : Evaluation (Region m B)) :
    fill (fun i v => v = p i) old r ↔ r = numberFill p := by
  unfold fill
  rw [put_exact]
  simp only [up_iff,exists_eq_left]
  rw [overwrite p old,numberFill_single]

end FastLDMI.Audit.ScalarMachine
