import GMP.Screen.Labels

/-! # Committing both links after the trial succeeds -/

namespace GMP.Screen

open GMP.Execution GMP.Reduction.ArrayCode

/-- Keep the destination, its weights and the sum while handing
the parent array to the first update. -/
def passParents :
    M ((((Edge × Cells) × ℕ) × ℕ) × ℕ) (((ℕ × Array ℕ) × ℕ) × Array ℕ) :=
  .comp (.split (.comp .fst .fst) .arg) <|
  .comp (.split (.split .snd .swap) .arg) <|
  .comp (.split .unassoc .arg) carryRight

def attach : P (Edge × Cells) Cells :=
  .bind (.read .index (.snd (.snd .arg)) (.fst (.fst .arg)) (number 0)) <|
  .bind (.read .index (.snd (.snd (.fst .arg))) (.snd (.fst (.fst .arg))) (number 0)) <|
  .bind (.idx .add (.snd (.fst .arg)) (.snd .arg)) <|
  .pipe (.update .index passParents
    (.fst (.fst (.fst (.fst (.fst .arg)))))
    (.snd (.fst (.fst (.fst (.fst .arg)))))) <|
  .pipe (.update .index (.comp (.split (.comp .fst .snd) .arg) .swap)
    (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) <|
  .value .arg

def second : P (Edge × Cells) Cells :=
  .bind (.input (.pair (.snd (.snd .arg)) (.fst .arg)) smaller) <|
  .input (.comp (.split .snd .arg) .swap) attach

def commit : P (Pair × Cells) Cells :=
  .input (.comp .assoc carryLeft) (.pipe (.frame attach) second)

theorem attach_run (s : Edge × Cells) :
    run attach s = Greedy.attach s.2 s.1.1 s.1.2 := rfl

theorem second_run (s : Edge × Cells) :
    run second s = Greedy.joinSecond s.2 s.1 := by
  simp only [second,run_bind,val_input,smaller_run,ReadView.run,run_input,Transfer.run,attach_run]
  rfl

theorem commit_run (s : Pair × Cells) : run commit s = Greedy.commit s.2 s.1 := by
  simp only [commit,carryLeft,run_input,Transfer.run,run_pipe,Cost.bind,run_frame,attach_run,
    second_run]
  rfl

end GMP.Screen
