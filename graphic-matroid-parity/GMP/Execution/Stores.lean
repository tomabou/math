import GMP.Execution.Slots

/-!
# Writing a sparse index with three ordinary updates

The following code keeps the three addresses distinct from the
stored values and transfers ownership at each update. There is no
sparse instruction anywhere in the physical implementation.
-/

namespace GMP.Execution.Table

open GMP.Cost GMP.Structures.Raw ScalarTrace

private def valNat {F X : Type} (n : ℕ) : ReadView F X ℕ := .lit .index n

private abbrev Request := State × ℕ × ℕ
private abbrev Located := (Request × ℕ × Bool) × ℕ × ℕ
private abbrev Pending := ((((Located × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
private abbrev Updates := ℕ × ℕ × ℕ × ℕ × ℕ

private def updates (F : Type) : Format F false Updates :=
  .pair .index (.pair .index (.pair .index (.pair .index .index)))

/-- Retain the new count, data address and value, reverse address
and key, together with the unique owner of the buffer. -/
private def buffer (F : Type) : Transfer F Pending (Updates × Array ℕ) :=
  .comp (.save (updates F)
    (.pair (.snd (.fst (.fst (.fst (.fst .arg)))))
    (.pair (.snd .arg)
    (.pair (.snd (.snd (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))))
    (.pair (.snd (.fst (.fst .arg)))
      (.fst (.snd (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))))))))) <|
  .comp .swap (.split .arg
    (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))))))))

/-- Update the inverse position, the stored value and the reverse key. -/
private def stores (F : Type) : Code F Pending State :=
  .pipe (.update .index (buffer F) (.snd (.fst .arg))
    (.fst (.snd (.fst (.fst (.fst (.fst (.fst .arg)))))))) <|
  .pipe (.update .index .arg (.fst (.snd (.fst .arg))) (.fst (.snd (.snd (.fst .arg))))) <|
  .update .index (.split .fst .arg) (.fst (.snd (.snd (.snd (.fst .arg)))))
    (.snd (.snd (.snd (.snd (.fst .arg)))))

/-- Choose the position of a present key, or the next free position.
The second component is the increment of the count. -/
private def position (F : Type) : ScalarTerm F (Request × ℕ × Bool) (ℕ × ℕ) :=
  .branch (.value .bit (.snd (.snd .arg)))
    (.value (.pair .index .index) (.pair (.fst (.snd .arg)) (valNat 0)))
    (.value (.pair .index .index) (.pair (.fst (.fst (.fst .arg))) (valNat 1)))

def putCells (F : Type) : Code F Request State :=
  .bind (.input (.pair (.fst .arg) (.fst (.snd .arg))) (slotTerm F)) <|
  .bind (position F) <|
  .bind (.idx .add (.fst (.fst (.fst (.fst .arg)))) (.snd (.snd .arg))) <|
  .bind (.idx .mul (valNat 3) (.fst (.snd (.fst .arg)))) <|
  .bind (.idx .add (.snd .arg) (valNat 2)) <|
  .bind (.idx .mul (valNat 3) (.fst (.snd (.fst (.fst (.fst (.fst (.fst .arg)))))))) <|
  .bind (.idx .add (.snd .arg) (valNat 1)) <|
  stores F

def writeCells (F : Type) : Code F (Backing × ℕ × ℕ) Backing :=
  .branch (.idx .lt (.fst (.snd .arg)) (.fst (.fst .arg)))
    (.input .assoc (.frame (putCells F))) (.value .fst)

variable (F : Type) [Field F] [DecidableEq F]

theorem putCells_eval (s : State) (i v : ℕ) :
    (putCells F).eval (s,i,v) = put s i v := by
  rfl

theorem writeCells_eval (a : Backing) (i v : ℕ) :
    (writeCells F).eval (a,i,v) = edit (a,i,v) := by
  simp only [writeCells,Code.eval,ScalarTerm.eval,ReadView.run,Transfer.run,
    edit,carry,putCells_eval]
  rfl

theorem writeCells_realizes {s : Sparse} {a : Backing}
    (h : Sparse.Models s a) (i v : ℕ) :
    let r := (writeCells F).eval (a,i,v)
    let q := (Code.sparseWrite (F := F)).eval (s,i,v)
    Sparse.Models q.1 r.1 ∧ r.2 = q.2 := by
  rw [writeCells_eval]
  exact realizes_write h i v

end GMP.Execution.Table
