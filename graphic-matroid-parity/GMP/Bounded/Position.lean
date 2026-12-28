import GMP.Bounded.Offsets

/-!
# Validating the slot without addressing stale storage

For an in-range key there is always at least one physical row. If
the candidate is stale, read the key field of row zero and discard
the result. Arithmetic on the rejected candidate is unnecessary.
-/

namespace GMP.Execution.Bounded

open GMP.Cost GMP.Structures.Raw ScalarTrace

def position (F : Type) : ScalarTerm F (State × ℕ) (ℕ × Bool) :=
  .bind (triple (.snd .arg)) <|
  .bind (.read .index (.snd (.fst (.fst .arg))) (.snd .arg) (.lit .index 0)) <|
  .bind (.idx .lt (.snd .arg) (.fst (.fst (.fst (.fst .arg))))) <|
  .bind (.input (.pair (.snd (.fst .arg)) (.snd .arg)) (index F)) <|
  .bind (twoMore (.snd .arg)) <|
  .bind (.read .index (.snd (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))
    (.snd .arg) (.lit .index 0)) <|
  .bind (.idx .eq (.snd .arg) (.snd (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))) <|
  .bind (.conj (.snd (.fst (.fst (.fst (.fst .arg))))) (.snd .arg)) <|
  .value (.pair .index .bit) (.pair (.snd (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))
    (.snd .arg))

/-- Position selection takes the same steps for a hit and a miss. -/
def positionEvents : List Event :=
  [.arithmetic,.assign,.arithmetic,.assign,.load,.assign,.compare,.assign,
    .guard,.assign,.arithmetic,.assign,.arithmetic,.assign,
    .arithmetic,.assign,.arithmetic,.assign,.load,.assign,
    .compare,.assign,.logic,.assign]

def candidate (s : State) (i : ℕ) : ℕ :=
  if pos s i < s.1 then pos s i else 0

theorem row {n : ℕ} {s : State} {i : ℕ} (h : Valid n s) (hi : i < n) :
    candidate s i < n := by
  have a := h.small
  unfold candidate
  split <;> omega

variable (F : Type) [Field F] [DecidableEq F]

theorem position_domain {n : ℕ} {s : State} {i : ℕ} (h : Valid n s) (hi : i < n) :
    (position F).Defined (s,i) := by
  have space := h.space
  have k := row h hi
  simp only [position,ScalarTerm.Defined,Index.allowed,ScalarTerm.eval,
    triple_run,more_run,index_run,ReadView.run,Format.access,Index.run,op,
    triple_domain,more_domain,index_domain,true_and, and_true,decide_eq_true_eq]
  change 3*i < s.2.size ∧ 3*candidate s i+2 < s.2.size
  omega

theorem position_run (s : State) (i : ℕ) :
    (position F).eval (s,i) = ((pos s i,decide (Seen s i)),positionEvents) := by
  simp only [position,ScalarTerm.eval,triple_run,more_run,index_run,ReadView.run,
    Format.access,Index.run,op,pureVal,join,decide_eq_true_eq]
  have eq :
      (decide (pos s i < s.1) && decide (key s (candidate s i) = i)) = decide (Seen s i) := by
    by_cases hn : pos s i < s.1 <;> simp [candidate,Seen,hn]
  exact congrArg (fun a => ((pos s i,a),positionEvents)) eq

end GMP.Execution.Bounded
