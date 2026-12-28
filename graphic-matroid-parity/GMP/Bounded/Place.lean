import GMP.Bounded.Position

/-!
# A validated sparse update

The retained five scalars determine the count and both remaining
updates once the first slot has been written. All three addresses
are in the reserved region, including the reverse address on a miss.
-/

namespace GMP.Execution.Bounded

open GMP.Cost GMP.Structures.Raw ScalarTrace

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
private def select (F : Type) : ScalarTerm F (Request × ℕ × Bool) (ℕ × ℕ) :=
  .branch (.value .bit (.snd (.snd .arg)))
    (.value (.pair .index .index) (.pair (.fst (.snd .arg)) (.lit .index 0)))
    (.value (.pair .index .index) (.pair (.fst (.fst (.fst .arg))) (.lit .index 1)))

def place (F : Type) : Code F Request State :=
  .bind (.input (.pair (.fst .arg) (.fst (.snd .arg))) (position F)) <|
  .bind (select F) <|
  .bind (.idx .add (.fst (.fst (.fst (.fst .arg)))) (.snd (.snd .arg))) <|
  .bind (triple (.fst (.snd (.fst .arg)))) <|
  .bind (twoMore (.snd .arg)) <|
  .bind (triple (.fst (.snd (.fst (.fst (.fst (.fst (.fst .arg)))))))) <|
  .bind (.idx .add (.snd .arg) (.lit .index 1)) <|
  stores F

def update (F : Type) : Code F (Backing × ℕ × ℕ) Backing :=
  .branch (.idx .lt (.fst (.snd .arg)) (.fst (.fst .arg)))
    (.input .assoc (.frame (place F))) (.value .fst)

def placeEvents : List Event :=
  positionEvents ++ [.assign,.guard,.assign,.arithmetic,.assign,
    .arithmetic,.assign,.arithmetic,.assign,.arithmetic,.assign,.arithmetic,.assign,
    .arithmetic,.assign,.arithmetic,.assign,.arithmetic,.assign,
    .store,.assign,.store,.assign,.store]

variable (F : Type) [Field F] [DecidableEq F]

private theorem select_domain (s : State) (i v : ℕ) (p : ℕ × Bool) :
    (select F).Defined ((s,i,v),p) := by
  refine ⟨trivial,?_⟩
  split <;> trivial

private theorem select_run (s : State) (i v : ℕ) :
    (select F).eval ((s,i,v),(pos s i,decide (Seen s i))) =
       ((slot s i, if Seen s i then 0 else 1),[.guard]) := by
  simp only [select,ScalarTerm.eval,ReadView.run,pureVal,choose,decide_eq_true_eq,slot]
  by_cases h : Seen s i <;> simp only [h,ite_true,ite_false] <;> rfl

private def pending (s : State) (i v : ℕ) : Pending :=
  ((((((((s,i,v),(pos s i,decide (Seen s i))),(slot s i, if Seen s i then 0 else 1)),
    GMP.Structures.Raw.next s i),3*slot s i),3*slot s i+2),3*i),3*i+1)

private theorem stores_domain {s : State} {i n : ℕ} (h : Valid n s) (hi : i < n) (v : ℕ) :
    (stores F).Defined (pending s i v) := by
  have space := h.space
  have valid := h.slot_lt hi
  simp only [stores,Code.Defined,Code.eval,pending,ReadView.run,buffer,Transfer.run,
    ScalarTrace.set,Format.access,post,Array.size_setIfInBounds]
  omega

theorem place_domain {s : State} {i n : ℕ} (h : Valid n s) (hi : i < n) (v : ℕ) :
    (place F).Defined (s,i,v) := by
  refine ⟨position_domain F h hi,select_domain F _ _ _ _,trivial,triple_domain _ _,
    more_domain _ _,triple_domain _ _,trivial,?_⟩
  simp only [ScalarTerm.eval,position_run,select_run,ReadView.run,Index.run,op,triple_run,more_run]
  exact stores_domain F h hi v

theorem place_run (s : State) (i v : ℕ) :
    (place F).eval (s,i,v) = (store s i v,placeEvents) := by
  simp only [place,Code.eval,ScalarTerm.eval,position_run,select_run,ReadView.run,Index.run,
    op,triple_run,more_run,join]
  rfl

/-- The store and validation code, including its internal projections,
uses only the two unit literals. -/
theorem place_small (F : Type) : Constants.literals (place F) = [] := by
  simp [place,select,stores,buffer,position,index,twoMore,triple,Constants.literals,
    Constants.term,Constants.view,Constants.fields,Constants.transfer]

end GMP.Execution.Bounded
