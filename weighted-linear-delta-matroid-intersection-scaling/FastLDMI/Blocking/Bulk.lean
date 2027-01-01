import FastLDMI.Blocking.B11
import FastLDMI.Blocking.Solve

/-!
A success history selects pairwise disjoint records. Feasibility in the
final table is equivalent to being a fresh feasible extension in the
original table. This is the statement needed when redirecting the last
exit of a child to a higher-stage record.
-/

namespace FastLDMI.Blocking.Root
open Shape

variable {K : Type} [Field K] {n r : ℕ} {s : Shape n}
  {w v : Board K s} {L : List (Move s)}

namespace Plays

theorem skew (h : Plays K s w L v) (a : Skew w.2) : Skew v.2 := by
  induction h with
  | nil => exact a
  | cons ok _ ih => exact ih (a.next ok.2)

theorem transfer (h : Plays K s w L v) (a : Skew w.2) (x : s.Slice) :
    s.Feasible K v x ↔
      s.Separate (s.used L) x ∧ s.Feasible K w (s.join (s.used L) x) := by
  induction h generalizing x with
  | nil => simp [Shape.used]
  | @cons w v z L ok _ ih =>
    have k := ih (a.next ok.2)
    have regular : s.Feasible K (s.play K w z) (s.used L) := by
      simpa using ((k s.blank).mp (feasible_blank _ _)).2
    have sep := ok.1.separate regular.1
    rw [k,used,join_sep,join_assoc]
    constructor
    · rintro ⟨fresh,fit⟩
      have head := ok.1.separate fit.1
      exact ⟨⟨((sep_join ..).mp head).2,fresh⟩,(ok.extend a head).mpr fit⟩
    · rintro ⟨⟨head,fresh⟩,fit⟩
      exact ⟨fresh,(ok.extend a ((sep_join ..).mpr ⟨sep,head⟩)).mp fit⟩

theorem feasible (h : Plays K s w L v) (a : Skew w.2) : s.Feasible K w (s.used L) := by
  simpa using ((h.transfer a s.blank).mp (feasible_blank _ _)).2

theorem count (h : Plays K s w L v) (a : Skew w.2) :
    s.terminals (s.used L) = 2*L.length := by
  induction h with
  | nil =>
    have aux {n} (s : Shape n) : s.terminals s.blank = 0 := by
      induction s with
      | base => rfl
      | step s n ih => exact ih
    exact aux s
  | @cons w v z L ok rest ih =>
    have reg := rest.feasible (a.next ok.2)
    have sep := ok.1.separate reg.1
    rw [used,sep.count,ok.1.two,ih (a.next ok.2),List.length_cons]
    omega

end Plays

def Blocked (K : Type) [Field K] (s : Shape n) (w : Board K s) (x : s.Slice) :=
  ∀ y, s.Separate x y → s.terminals y = 2 → ¬ s.Feasible K w (s.join x y)

structure Bulk (K : Type) [Field K] (s : Shape n) (w : Board K s)
    (r : ℕ) (L : List (Move s)) : Prop where
  feasible : s.Feasible K w (s.used L)
  count : s.terminals (s.used L) = 2*L.length
  limit : L.length ≤ r
  maximal : L.length < r → Blocked K s w (s.used L)

theorem ValidList.bulk (h : ValidList K s w r L) (a : Skew w.2) : Bulk K s w r L := by
  obtain ⟨v,ok,lim,done⟩ := h
  refine ⟨ok.feasible a,ok.count a,lim,?_⟩
  intro small y sep count fit
  obtain ⟨z,path,_⟩ := Feasible.can (ok.skew a)
    ((ok.transfer a y).mpr ⟨sep,fit⟩) count
  exact done small z path

end FastLDMI.Blocking.Root
