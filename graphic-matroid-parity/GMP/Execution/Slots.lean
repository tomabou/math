import GMP.Execution.Header

/-!
# Reading a sparse index using only scalar and dense-array instructions

A row occupies offsets 0, 1 and 2 of a three-cell group. The first
read yields a candidate slot j. It can have arbitrary old contents.
The second read is a reverse lookup. The third gets the data, which
are used only after a successful round trip.
-/

namespace GMP.Execution.Table

open GMP.Cost GMP.Structures.Raw

private def number {F X : Type} (n : ℕ) : ReadView F X ℕ := .lit .index n

/-- Return the inverse position and the result of its validation. -/
def slotTerm (F : Type) : ScalarTerm F (State × ℕ) (ℕ × Bool) :=
  .bind (.idx .mul (number 3) (.snd .arg)) <|
  .bind (.read .index (.snd (.fst (.fst .arg))) (.snd .arg) (number 0)) <|
  .bind (.idx .lt (.snd .arg) (.fst (.fst (.fst (.fst .arg))))) <|
  .bind (.idx .mul (number 3) (.snd (.fst .arg))) <|
  .bind (.idx .add (.snd .arg) (number 2)) <|
  .bind (.read .index (.snd (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))
    (.snd .arg) (number 0)) <|
  .bind (.idx .eq (.snd .arg) (.snd (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))) <|
  .bind (.conj (.snd (.fst (.fst (.fst (.fst .arg))))) (.snd .arg)) <|
  .value (.pair .index .bit) (.pair (.snd (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))
    (.snd .arg))

def cellTerm (F : Type) : ScalarTerm F (State × ℕ) ℕ :=
  .bind (slotTerm F) <|
  .bind (.idx .mul (number 3) (.snd (.fst .arg))) <|
  .bind (.idx .add (.snd .arg) (number 1)) <|
  .bind (.read .index (.snd (.fst (.fst (.fst (.fst .arg))))) (.snd .arg) (number 0)) <|
  .branch (.value .bit (.snd (.snd (.fst (.fst (.fst .arg))))))
    (.value .index (.snd .arg)) (.value .index (number 0))

def readCells (F : Type) : ScalarTerm F (Backing × ℕ) ℕ :=
  .input (.pair (.snd (.fst .arg)) (.snd .arg)) (cellTerm F)

variable (F : Type) [Field F] [DecidableEq F]

theorem slotTerm_eval (s : State) (i : ℕ) :
    (slotTerm F).eval (s,i) = check s i := rfl

theorem cellTerm_eval (s : State) (i : ℕ) :
    (cellTerm F).eval (s,i) = get s i := rfl

/-- Agreement includes the value and all events, also for a stale slot. -/
theorem readCells_eval {s : Sparse} {a : Backing} (h : Sparse.Models s a) (i : ℕ) :
    (readCells F).eval (a,i) = (ScalarTerm.sparse (F := F)).eval (s,i) :=
  (cellTerm_eval F a.2 i).trans (realizes_read h i)

theorem readCells_cost (a : Backing) (i : ℕ) :
    ((readCells F).eval (a,i)).2.length = 24 := by
  change ((cellTerm F).eval (a.2,i)).2.length = _
  rw [cellTerm_eval,get_log]
  rfl

end GMP.Execution.Table
