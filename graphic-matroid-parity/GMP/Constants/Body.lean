import GMP.Constants.Iteration
import GMP.Constants.Term

/-!
# Execute a finite program with a precomputed tuple

The translated body carries the tuple as its first argument and
returns it unchanged. Projections, pairing, framing and transfers
use no extra scalar events. The theorem is an equality of logs.
-/

namespace GMP.Execution.Constants

variable {F X Y : Type} {ks : List ℕ} [Field F] [DecidableEq F]

theorem body (a : Code F X Y) (h : literals a ⊆ ks) :
    ∃ b : Code F (Pool ks × X) (Pool ks × Y),
    literals b = [] ∧ ∀ x, b.eval (pool ks,x) = attach ks (a.eval x) := by
  induction a with
  | value a =>
    obtain ⟨v,c,e⟩ := move a h
    exact ⟨.value v,c,by simp [Code.eval,pureVal,attach,e]⟩
  | observe a =>
    obtain ⟨v,c,e⟩ := expression a h
    refine ⟨.input (.comp (.save (format F ks) (.fst .arg)) .swap)
      (.frame (.observe v)),?_,?_⟩
    · simp [literals,transfer,view,c]
    simp [Code.eval,Transfer.run,ReadView.run,carry,e,attach]
  | input a _ ih =>
    rw [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := move a h.1
    obtain ⟨q,s,t⟩ := ih h.2
    exact ⟨.input v q,by simp [literals,c,s],by simp [Code.eval,e,t]⟩
  | output _ a ih =>
    rw [literals,List.append_subset] at h
    obtain ⟨p,s,t⟩ := ih h.1
    obtain ⟨v,c,e⟩ := move a h.2
    exact ⟨.output p v,by simp [literals,s,c],by simp [Code.eval,t,post,attach,e]⟩
  | frame _ ih =>
    obtain ⟨p,s,t⟩ := ih h
    refine ⟨.input turn (.output (.frame p) turn),?_,?_⟩
    · simp [literals,turn,transfer,s]
    simp [turn,Code.eval,Transfer.run,carry,post,t,attach]
  | branch a _ _ l r =>
    simp only [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := expression a h.1.1
    obtain ⟨p,s,t⟩ := l h.1.2
    obtain ⟨q,u,f⟩ := r h.2
    refine ⟨.branch v p q,by simp [literals,c,s,u],?_⟩
    intro x
    simp only [Code.eval,e,t,f,choose,attach]
    split <;> rfl
  | bind a _ ih =>
    rw [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := expression a h.1
    obtain ⟨q,s,t⟩ := ih h.2
    refine ⟨.bind v (.input .assoc q),?_,?_⟩
    · simp [literals,transfer,c,s]
    simp [Code.eval,e,join,Transfer.run,t,attach]
  | invoke d a _ _ l r =>
    simp only [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := read a h.1.1
    obtain ⟨p,s,t⟩ := l h.1.2
    obtain ⟨q,u,f⟩ := r h.2
    refine ⟨.invoke (.pair (format F ks) d) (.pair (.fst .arg) v) p
      (.input (.comp (.split .arg .snd) .assoc) q),?_,?_⟩
    · simp [literals,transfer,view,c,s,u]
    simp [Code.eval,ReadView.run,e,join,t,Transfer.run,f,attach]
  | pipe _ _ l r =>
    rw [literals,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l h.1
    obtain ⟨q,u,f⟩ := r h.2
    exact ⟨.pipe p q,by simp [literals,s,u],by simp [Code.eval,join,t,attach,f]⟩
  | alloc d n y =>
    rw [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := read n h.1
    obtain ⟨w,s,t⟩ := read y h.2
    refine ⟨.output (.extend d v w) (.split .fst .arg),?_,?_⟩
    · simp [literals,transfer,c,s]
    simp [Code.eval,post,Transfer.run,e,t,attach]
  | extend d n y =>
    rw [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := read n h.1
    obtain ⟨w,s,t⟩ := read y h.2
    refine ⟨.output (.extend d v w) .assoc,?_,?_⟩
    · simp [literals,transfer,c,s]
    simp [Code.eval,post,Transfer.run,e,t,attach]
  | update d a i y =>
    simp only [literals,List.append_subset] at h
    obtain ⟨p,c,e⟩ := move a h.1.1
    obtain ⟨v,s,t⟩ := read i h.1.2
    obtain ⟨w,u,f⟩ := read y h.2
    refine ⟨.output (.update d (.comp p .unassoc) v w) .assoc,?_,?_⟩
    · simp [literals,transfer,c,s,u]
    simp [Code.eval,post,Transfer.run,e,t,f,attach]
  | store d a i y =>
    simp only [literals,List.append_subset] at h
    obtain ⟨p,c,e⟩ := move a h.1.1
    obtain ⟨v,s,t⟩ := read i h.1.2
    obtain ⟨w,u,f⟩ := read y h.2
    refine ⟨.update d p v w,?_,?_⟩
    · simp [literals,c,s,u]
    simp [Code.eval,post,e,t,f,attach]
  | reserve => exact ⟨.frame .reserve,rfl,fun _ => rfl⟩
  | sparseWrite => exact ⟨.frame .sparseWrite,rfl,fun _ => rfl⟩
  | fresh d => exact ⟨.frame (.fresh d),rfl,fun _ => rfl⟩
  | append d => exact ⟨.frame (.append d),rfl,fun _ => rfl⟩
  | exchange d => exact ⟨.frame (.exchange d),rfl,fun _ => rfl⟩
  | loop n _ ih =>
    rw [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := read n h.1
    obtain ⟨p,s,t⟩ := ih h.2
    refine ⟨.loop v (.input turn p),?_,?_⟩
    · simp [literals,turn,transfer,c,s]
    intro x
    rw [Code.eval,e,Code.eval]
    apply repeat_pool
    simp [Code.eval,turn,Transfer.run,t]
  | untilFlag n _ ih =>
    rw [literals,List.append_subset] at h
    obtain ⟨v,c,e⟩ := read n h.1
    obtain ⟨p,s,t⟩ := ih h.2
    refine ⟨.untilFlag v (.input turn (.output p .unassoc)),?_,?_⟩
    · simp [literals,turn,transfer,c,s]
    intro x
    rw [Code.eval,e,Code.eval]
    apply stop_pool
    simp [Code.eval,turn,post,Transfer.run,t,attach]

end GMP.Execution.Constants
