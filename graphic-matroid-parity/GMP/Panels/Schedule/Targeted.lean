import GMP.Panels.CutStream

/-!
# Computing an exact target array of terminal dates

Only first-index signals from open owners can trigger a notice.
Every owner with a changed date occurs in the stream, and all
repetitions of a notice are idempotent.
-/

namespace GMP.Panels.Cuts

open Commit

variable {n : ℕ} {F : Forest} {G : Scheme F} {D E : Dates} {w : Tally} {b : Book}
  {xs : List (Fin n)}

def message (w : Tally) (b : Book) (x : Fin n) := signal w (b.info x.val) x.val

def Consistent (G : Scheme F) (D E : Dates) (s : Signal) :=
  s.1 = true → s.2.1 < G.count ∧ s.2.2 = E s.2.1 ∧ Advance F (G.ids s.2.1) (D s.2.1) s.2.2

theorem Consistent.after {s t : Signal} (orig : Consistent G D E s)
    (next : Consistent G D E t) : Consistent G (effect D s) E t := by
  intro ht
  obtain ⟨inside,target,ok⟩ := next ht
  refine ⟨inside,target,?_⟩
  rw [effect]
  split
  · next hs =>
    by_cases e : t.2.1 = s.2.1
    · have u : t.2.2 = s.2.2 := target.trans ((congrArg E e).trans (orig hs).2.1.symm)
      rw [e,Function.update_self,u]
      exact ⟨le_rfl,fun _ _ p => p⟩
    rw [Function.update_of_ne e]
    exact ok
  exact ok

theorem ScheduleOK.targeted
    (consistent : ∀ x ∈ xs, Consistent G D E (message w b x))
    (changed : ∀ i, D i ≠ E i → ∃ x ∈ xs, message w b x = (true,i,E i)) :
    ScheduleOK G w b D xs E := by
  induction xs generalizing D with
  | nil =>
    rw [ScheduleOK]
    exact funext fun i => by_contra fun bad => by simpa using changed i bad
  | cons x xs ih =>
    have now := consistent x List.mem_cons_self
    rw [ScheduleOK]
    refine ⟨fun h => ⟨(now h).1,(now h).2.2⟩,ih ?_ ?_⟩
    · intro y mem
      exact now.after (consistent y (List.mem_cons_of_mem _ mem))
    intro i diff
    change effect D (message w b x) i ≠ E i at diff
    have miss : D i ≠ E i := by
      intro eq
      apply diff
      rw [effect]
      split
      · next hs =>
        by_cases e : i = (message w b x).2.1
        · rw [e,Function.update_self,(now hs).2.1]
        rw [Function.update_of_ne e,eq]
      exact eq
    obtain ⟨y,m,news⟩ := changed i miss
    rcases List.mem_cons.mp m with rfl|m
    · rw [news] at diff
      simp [effect] at diff
    exact ⟨y,m,news⟩

end GMP.Panels.Cuts

