import FastLDMI.Arms.TF.Identical
import FastLDMI.Arms.Coordinates.Unique
import FastLDMI.Arms.Route.Query

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {X : Site V K}
    {P Q : List (Site V K)} {s t u : Finset V} {f r : V → K}
    {a b : List V} {n m l k : ℕ} {E : Engine V K} {D : Splitter V K}

omit [DecidableEq V] in
theorem Choose.same (p : Choose E r a n) (q : Choose E r b m) (e : Unique E) :
    a = b ∧ n = m := by
  cases p with
  | fetch t =>
    cases q with
    | fetch u =>
      obtain ⟨rfl,rfl⟩ := e t u
      exact ⟨rfl,rfl⟩

theorem Ask.same (p : Ask B D X r a n) (q : Ask B D X r b m) (e : Determined D) :
    a = b ∧ n = m := by
  cases p with
  | ask s t =>
    cases q with
    | ask u v =>
      obtain ⟨rfl,rfl⟩ := s.same u e
      obtain ⟨rfl,rfl⟩ := t.same v (s.unique e)
      exact ⟨rfl,rfl⟩

theorem Walk.same (p : Walk B (Ask B D) P r a n) (q : Walk B (Ask B D) P r b m)
    (e : Determined D) : a = b ∧ n = m := by
  induction p generalizing b m with
  | nil => cases q;exact ⟨rfl,rfl⟩
  | skip y _ ih =>
    cases q with
    | skip _ u =>
      obtain ⟨rfl,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
    | take w => exact (w y).elim
  | take w s _ ih =>
    cases q with
    | skip y => exact (w y).elim
    | take _ u v =>
      obtain ⟨rfl,rfl⟩ := s.same u e
      obtain ⟨rfl,rfl⟩ := ih v
      exact ⟨rfl,rfl⟩

theorem Run.same (p : Run B D P f r a n) (q : Run B D P f r b m) (e : Determined D) :
    a = b ∧ n = m := by
  cases p with
  | execute s =>
    cases q with
    | execute t =>
      obtain ⟨rfl,rfl⟩ := s.same t e
      exact ⟨rfl,rfl⟩

end FastLDMI.Arms.Route

