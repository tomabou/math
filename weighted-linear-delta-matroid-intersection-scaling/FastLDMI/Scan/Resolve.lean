import FastLDMI.Scan.Join
import FastLDMI.Scan.Collision

/-!
# Choosing which groups to merge using two scalar times

The scan can restart after each merge. Each restart lowers the number
of group names, which bounds the cost without any dynamic path data
structure.
-/
open Matrix
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {a : Option V} {i j : V}

def up (s : State V K) (i : V) := s.merge i ((s.parent i).getD i)

def resolve (s : State V K) (i : V) (a : Option V) :=
  let j := a.getD i
  if s.rank a < s.born i then s.up i
  else if s.born j < s.born i then s.up i
  else if s.born i < s.born j then s.up j
  else s.merge j i

namespace Valid
variable (h : s.Valid M)
include h

theorem up (e : s.active i) (hot : M.hot i) (b : s.touch M i a)
    (lt : s.rank a < s.born i) :
    (s.up i).Valid M ∧ (s.up i).fuel < s.fuel := by
  obtain ⟨j,d,r⟩ := h.previous e hot b lt
  have q := h.prev e
  have out := h.prev_out e
  rw [d,known_some] at q
  rw [d] at out
  have diff : s.tag i ≠ s.tag j := Ne.symm out
  have t : s.born j ≤ s.born i := by unfold born; rw [d,rank]; exact (h.before q).le
  rw [State.up,d]
  exact ⟨h.merge ⟨(h.eligible q).active,diff,hot,r,t⟩,merge_fuel diff⟩

theorem resolve (e : s.free D i) (x : s.earliest D i a) :
    (s.resolve i a).Valid M ∧ (s.resolve i a).fuel < s.fuel := by
  have hot := h.clash_hot e x.1
  by_cases lt : s.rank a < s.born i
  · rw [State.resolve,if_pos lt]
    exact h.up e.active hot (h.clash_touch x.1) lt
  obtain ⟨j,rfl,g⟩ := h.inside e x (le_of_not_gt lt)
  have q := (h.eligible (i := j) x.1.1).active
  simp only [State.resolve,if_neg lt,Option.getD_some]
  split
  · rename_i t
    exact h.up e.active hot (h.touch_move (h.facts.symm g) (h.parent_touch q)) t
  split
  · rename_i t
    exact h.up q (h.facts.heat g hot) (h.touch_move g (h.parent_touch e.active)) t
  · rename_i t
    have diff : s.tag j ≠ s.tag i := x.1.2.1
    exact ⟨h.merge ⟨e.active,diff,h.facts.heat g hot,h.facts.symm g,le_of_not_gt (by omega)⟩,
      merge_fuel diff⟩

end Valid
end FastLDMI.Scan.State
