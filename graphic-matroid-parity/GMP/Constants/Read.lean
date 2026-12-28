import GMP.Constants.Syntax

/-!
# Reading index literals from a fixed tuple

Each index is projected from the tuple by a finite path in the
syntax. No search, array lookup or arithmetic is needed here.
-/

namespace GMP.Execution.Constants

open ScalarTrace

variable {F X Y : Type} {ks : List ℕ}

private theorem lookup (F : Type) {a : ℕ} (h : a ∈ ks) :
    ∃ v : ReadView F (Pool ks) ℕ, view v = [] ∧ v.run (pool ks) = a := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | mem
    · exact ⟨.snd .arg,rfl,rfl⟩
    obtain ⟨v,t,e⟩ := ih mem
    exact ⟨.comp (.fst .arg) v,t,e⟩

private theorem fixed {b : Bool} {Y : Type} (d : Format F b Y) (e : b = false) (y : Y)
    (h : fields (e ▸ d : Format F false Y) y ⊆ ks) :
    ∃ v : ReadView F (Pool ks) Y, view v = [] ∧ v.run (pool ks) = y := by
  induction d with
  | unit => exact ⟨.lit .unit y,by simp [view,fields],rfl⟩
  | bit => exact ⟨.lit .bit y,by simp [view,fields],rfl⟩
  | field => exact ⟨.lit .field y,by simp [view,fields],rfl⟩
  | index =>
    cases e
    by_cases b : y ≤ 1
    · exact ⟨.lit .index y,by simp [view,fields,b],rfl⟩
    exact lookup F (h (by simp [fields,b]))
  | sparse | table => contradiction
  | pair a b l r =>
    cases e
    rw [fields,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l rfl y.1 h.1
    obtain ⟨q,u,v⟩ := r rfl y.2 h.2
    exact ⟨.pair p q,by simp [view,s,u],by simp [ReadView.run,t,v]⟩

/-- The original input is the second projection. A literal can now
be obtained from the first. Products and projections remain free. -/
theorem read (v : ReadView F X Y) (h : view v ⊆ ks) :
    ∃ w : ReadView F (Pool ks × X) Y,
      view w = [] ∧ ∀ x, w.run (pool ks,x) = v.run x := by
  induction v with
  | arg => exact ⟨.snd .arg,rfl,fun _ => rfl⟩
  | lit a y =>
    obtain ⟨p,t,e⟩ := fixed a rfl y h
    exact ⟨.comp (.fst .arg) p,t,fun _ => e⟩
  | fst _ ih =>
    obtain ⟨p,t,e⟩ := ih h
    exact ⟨.fst p,t,fun x => congrArg Prod.fst (e x)⟩
  | snd _ ih =>
    obtain ⟨p,t,e⟩ := ih h
    exact ⟨.snd p,t,fun x => congrArg Prod.snd (e x)⟩
  | pair _ _ l r =>
    rw [view,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l h.1
    obtain ⟨q,u,v⟩ := r h.2
    exact ⟨.pair p q,by simp [view,s,u],by simp [ReadView.run,t,v]⟩
  | comp _ _ l r =>
    rw [view,List.append_subset] at h
    obtain ⟨p,s,t⟩ := l h.1
    obtain ⟨q,u,v⟩ := r h.2
    exact ⟨.comp (.pair (.fst .arg) p) q,by simp [view,s,u],
      by simp [ReadView.run,t,v]⟩

end GMP.Execution.Constants
