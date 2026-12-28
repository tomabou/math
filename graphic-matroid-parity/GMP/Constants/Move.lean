import GMP.Constants.Read

/-!
# Routing the precomputed tuple through a transfer

A transfer may move an owned array. The additional tuple contains
only scalars and is handed to the two parts of a split in turn.
-/

namespace GMP.Execution.Constants

variable {F X Y W : Type} {ks : List ℕ}

/-- Exchange two arguments while leaving the first slot intact. -/
def turn : Transfer F (W × X × Y) (X × W × Y) :=
  .comp .unassoc (.comp (.split .swap .arg) .assoc)

private def cross : Transfer F ((W × X) × Y) ((W × Y) × X) :=
  .comp .assoc (.comp (.split .arg .swap) .unassoc)

/-- No array is duplicated or discarded by the extra routing. -/
theorem move (v : Transfer F X Y) (h : transfer v ⊆ ks) :
    ∃ w : Transfer F (Pool ks × X) (Pool ks × Y),
      transfer w = [] ∧ ∀ x, w.run (pool ks,x) = (pool ks,v.run x) := by
  induction v with
  | arg => exact ⟨.arg,rfl,fun _ => rfl⟩
  | save d v =>
    obtain ⟨w,t,e⟩ := read v h
    exact ⟨.comp (.save d w) .assoc,by simp [transfer,t],
      by simp [Transfer.run,e]⟩
  | take d v =>
    obtain ⟨w,t,e⟩ := read v h
    exact ⟨.comp (.save d w) (.split .fst .arg),by simp [transfer,t],
      by simp [Transfer.run,e]⟩
  | fst => exact ⟨.split .arg .fst,rfl,fun _ => rfl⟩
  | snd => exact ⟨.split .arg .snd,rfl,fun _ => rfl⟩
  | swap => exact ⟨.split .arg .swap,rfl,fun _ => rfl⟩
  | assoc => exact ⟨.split .arg .assoc,rfl,fun _ => rfl⟩
  | unassoc => exact ⟨.split .arg .unassoc,rfl,fun _ => rfl⟩
  | split _ _ l r =>
    rw [transfer,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l h.1
    obtain ⟨q,u,v⟩ := r h.2
    refine ⟨.comp .unassoc (.comp (.split p .arg) (.comp cross
      (.comp (.split q .arg) (.comp cross .assoc)))),?_,?_⟩
    · simp [transfer,cross,s,u]
    simp [cross,Transfer.run,t,v]
  | comp _ _ l r =>
    rw [transfer,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l h.1
    obtain ⟨q,u,v⟩ := r h.2
    exact ⟨.comp p q,by simp [transfer,s,u],by simp [Transfer.run,t,v]⟩

end GMP.Execution.Constants
