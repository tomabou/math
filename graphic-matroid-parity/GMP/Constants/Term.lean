import GMP.Constants.Read

/-!
# A read-only term with precomputed constants

The term returns just its original value. It only borrows the tuple
of constants, including when it binds the result of a first term.
-/

namespace GMP.Execution.Constants

variable {F X Y : Type} {ks : List ℕ} [Field F] [DecidableEq F]

theorem expression (v : ScalarTerm F X Y) (h : term v ⊆ ks) :
    ∃ w : ScalarTerm F (Pool ks × X) Y,
      term w = [] ∧ ∀ x, w.eval (pool ks,x) = v.eval x := by
  induction v with
  | value d a =>
    obtain ⟨p,s,t⟩ := read a h
    exact ⟨.value d p,s,by simp [ScalarTerm.eval,t]⟩
  | idx f a b =>
    rw [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := read a h.1
    obtain ⟨q,u,v⟩ := read b h.2
    exact ⟨.idx f p q,by simp [term,s,u],by simp [ScalarTerm.eval,t,v]⟩
  | field f a b =>
    rw [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := read a h.1
    obtain ⟨q,u,v⟩ := read b h.2
    exact ⟨.field f p q,by simp [term,s,u],by simp [ScalarTerm.eval,t,v]⟩
  | zero a =>
    obtain ⟨p,s,t⟩ := read a h
    exact ⟨.zero p,s,by simp [ScalarTerm.eval,t]⟩
  | neg a =>
    obtain ⟨p,s,t⟩ := read a h
    exact ⟨.neg p,s,by simp [ScalarTerm.eval,t]⟩
  | conj a b =>
    rw [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := read a h.1
    obtain ⟨q,u,v⟩ := read b h.2
    exact ⟨.conj p q,by simp [term,s,u],by simp [ScalarTerm.eval,t,v]⟩
  | disj a b =>
    rw [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := read a h.1
    obtain ⟨q,u,v⟩ := read b h.2
    exact ⟨.disj p q,by simp [term,s,u],by simp [ScalarTerm.eval,t,v]⟩
  | read d a i z =>
    simp only [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := read a h.1.1
    obtain ⟨q,u,v⟩ := read i h.1.2
    obtain ⟨r,g,b⟩ := read z h.2
    exact ⟨.read d p q r,by simp [term,s,u,g],by simp [ScalarTerm.eval,t,v,b]⟩
  | sparse => exact ⟨.input (.snd .arg) .sparse,rfl,fun _ => rfl⟩
  | size a =>
    obtain ⟨p,s,t⟩ := read a h
    exact ⟨.size p,s,by simp [ScalarTerm.eval,t]⟩
  | branch _ _ _ a l r =>
    simp only [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := a h.1.1
    obtain ⟨q,u,v⟩ := l h.1.2
    obtain ⟨z,g,b⟩ := r h.2
    exact ⟨.branch p q z,by simp [term,s,u,g],by simp [ScalarTerm.eval,t,v,b]⟩
  | bind _ _ l r =>
    rw [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l h.1
    obtain ⟨q,u,v⟩ := r h.2
    refine ⟨.bind p (.input
      (.pair (.fst (.fst .arg)) (.pair (.snd (.fst .arg)) (.snd .arg))) q),?_,?_⟩
    · simp [term,view,s,u]
    simp [ScalarTerm.eval,ReadView.run,t,v]
  | input a _ ih =>
    rw [term,List.append_subset] at h
    obtain ⟨p,s,t⟩ := read a h.1
    obtain ⟨q,u,v⟩ := ih h.2
    refine ⟨.input (.pair (.fst .arg) p) q,?_,?_⟩
    · simp [term,view,s,u]
    simp [ScalarTerm.eval,ReadView.run,t,v]

end GMP.Execution.Constants
