import GMP.Screen.Find
import GMP.Screen.Links

/-! # A charged, executable trial on an original pair -/

namespace GMP.Screen

open GMP.Execution GMP.Reduction.ArrayCode

variable {E : Type}

private def turn : M (Greedy.Working × Pair) (Array Bool × Pair × Cells) :=
  .comp .swap (.comp (.split .arg .swap) carryLeft)

private def linkInputs :
    M (E × ℕ × Greedy.Working × Pair) ((E × ℕ × Array Bool) × Pair × Cells) :=
  .comp (.split .arg (.split .arg turn)) (.comp (.split .arg .unassoc) .unassoc)

def accept : P (E × ℕ × Greedy.Working × Pair) (E × Greedy.Working) :=
  .input linkInputs <|
  .pipe (.frame commit) <|
  .pipe (.update .bit (.comp (.split (.split .arg .snd) .arg) carryRight)
    (.fst (.snd (.fst .arg))) (flag true)) <|
  .value .assoc

def attempt : P (E × ℕ × Greedy.Working × Pair) (E × Greedy.Working) :=
  .branch (.input (.snd (.snd (.snd .arg))) safe)
    accept (.value (.split .arg (.comp .snd .fst)))

private def route :
    M ((((ℕ × E × Greedy.Working) × Pair) × Pair) × Pair) (E × ℕ × Greedy.Working × Pair) :=
  .comp (.split (.comp .fst (.comp .fst carryLeft)) .arg) <|
  .comp .assoc (.split .arg .assoc)

/-- Read the pair, find four representatives and change both links
only if the resulting edges together preserve the forest. -/
def offer (edges : V E (Array ℕ)) : P (ℕ × E × Greedy.Working) (E × Greedy.Working) :=
  .bind (.input (.pair (.comp (.fst (.snd .arg)) edges) (.fst .arg)) labels) <|
  .pipe (locate (.fst (.fst (.snd (.snd (.fst .arg))))) (.snd .arg)) <|
  .bind (.input (.pair (.snd (.fst (.snd (.snd (.fst (.fst .arg)))))) (.snd .arg)) trial) <|
  .input route attempt

theorem accept_run (z : E × ℕ × Greedy.Working × Pair) :
    run accept z = keep z.1 (Greedy.accept z.2.1 z.2.2.1 z.2.2.2) := by
  simp only [accept,run_input,run_pipe,Cost.bind,run_frame,commit_run,run_value,Transfer.run]
  rfl

theorem attempt_run (z : E × ℕ × Greedy.Working × Pair) :
    run attempt z = keep z.1 (Greedy.attempt z.2.1 z.2.2.1 z.2.2.2) := by
  simp only [attempt,run_branch,val_input,ReadView.run,safe_run,Greedy.attempt,
    Cost.branch,accept_run,run_value,Transfer.run,keep]
  split <;> rfl

theorem offer_run (edges : V E (Array ℕ)) (z : ℕ × E × Greedy.Working) :
    run (offer edges) z = keep z.2.1 (Greedy.offer (edges.run z.2.1) z.1 z.2.2) := by
  simp only [offer,run_bind,val_input,ReadView.run,labels_run,run_pipe,Cost.bind,locate_run,
    keep,trial_run,run_input,route,carryLeft,Transfer.run,attempt_run]
  rfl

end GMP.Screen
