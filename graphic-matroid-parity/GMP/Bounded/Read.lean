import GMP.Bounded.Position

/-!
# An in-range sparse read

Reject indices outside the reservation before accessing a cell.
Within the range use the validated slot, then read the data field.
-/

namespace GMP.Execution.Bounded

open GMP.Cost GMP.Structures.Raw ScalarTrace

def dataTerm (F : Type) : ScalarTerm F (State × ℕ) ℕ :=
  .bind (position F) <|
  .bind (triple (.snd (.fst .arg))) <|
  .bind (.idx .add (.snd .arg) (.lit .index 1)) <|
  .bind (.read .index (.snd (.fst (.fst (.fst (.fst .arg))))) (.snd .arg) (.lit .index 0)) <|
  .branch (.value .bit (.snd (.snd (.fst (.fst (.fst .arg))))))
    (.value .index (.snd .arg)) (.value .index (.lit .index 0))

def load (F : Type) : ScalarTerm F (Backing × ℕ) ℕ :=
  .branch (.idx .lt (.snd .arg) (.fst (.fst .arg)))
    (.input (.pair (.snd (.fst .arg)) (.snd .arg)) (dataTerm F))
    (.value .index (.lit .index 0))

def dataEvents : List Event :=
  positionEvents ++ [.assign,.arithmetic,.assign,.arithmetic,.assign,
    .arithmetic,.assign,.load,.assign,.guard]

def loadEvents (n i : ℕ) : List Event :=
  .compare :: .guard :: (if i < n then dataEvents else [])

variable (F : Type) [Field F] [DecidableEq F]

theorem data_domain {n : ℕ} {s : State} {i : ℕ} (h : Valid n s) (hi : i < n) :
    (dataTerm F).Defined (s,i) := by
  refine ⟨position_domain F h hi,triple_domain _ _,trivial,?_,trivial,?_⟩
  · simp only [ScalarTerm.eval,triple_run,ReadView.run,Index.run,op,ScalarTerm.Defined]
    have := h.space
    omega
  · split <;> trivial

theorem data_run (s : State) (i : ℕ) :
    (dataTerm F).eval (s,i) = (value s i,dataEvents) := by
  simp only [dataTerm,ScalarTerm.eval,position_run,triple_run,ReadView.run,Format.access,
    Index.run,op,pureVal,join,choose,decide_eq_true_eq]
  by_cases h : Seen s i <;> simp only [value,h,ite_true,ite_false] <;> rfl

theorem load_domain {s : Sparse} {a : Backing} (h : s.Models a) (i : ℕ) :
    (load F).Defined (a,i) := by
  refine ⟨trivial,?_⟩
  change if decide (i < a.1) then (dataTerm F).Defined (a.2,i) else True
  simp only [h.1,decide_eq_true_eq]
  split
  · exact data_domain F h.2.1 ‹_›
  · trivial

theorem load_run {s : Sparse} {a : Backing} (h : s.Models a) (i : ℕ) :
    (load F).eval (a,i) = (s.value i,loadEvents s.size i) := by
  simp only [load,ScalarTerm.eval,data_run,ReadView.run,Index.run,op,pureVal,choose,
    decide_eq_true_eq,h.1,h.2.2,loadEvents]
  by_cases hi : i < s.size
  · simp only [hi,ite_true,List.cons_append,List.nil_append]
  · simp only [hi,ite_false,s.outside i (Nat.le_of_not_lt hi),List.cons_append,List.nil_append]

end GMP.Execution.Bounded
