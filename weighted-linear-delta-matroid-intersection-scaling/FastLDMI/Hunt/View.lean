import FastLDMI.Hunt.Range

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

/-- Once an axis is active and no longer a tag, its first-contact
record will never be used. Its confirmed direction is still available. -/
def Needed (s : State V K) (i : V) := s.mode i = .off ∨ s.tag i = i

structure View (s t : State V K) : Prop where
  tag : s.tag = t.tag
  kind : s.kind = t.kind
  stamp : s.stamp = t.stamp
  side : s.side = t.side
  coeff : s.coeff = t.coeff
  seen : ∀ i, Needed s i → s.seen i = t.seen i
  first : ∀ i, Needed s i → s.first i = t.first i
  last : s.last = t.last

namespace View
theorem refl (s : State V K) : View s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

variable (v : s.Valid M) (w : View s t)
include w

theorem mode : s.mode = t.mode := by unfold State.mode; rw [w.kind,w.tag]
theorem waits : s.waits D = t.waits D := by
  unfold State.waits State.free; rw [w.mode,w.stamp,w.tag]

theorem starts : s.starts = t.starts := by
  funext j; apply propext
  unfold State.starts; rw [← w.mode]
  by_cases g : s.mode j = .off
  · rw [w.seen _ (.inl g)]
  · simp [g]

theorem rank : s.rank = t.rank := by
  funext x; cases x <;> simp [State.rank,w.stamp]

theorem row : s.row D = t.row D := by
  funext x; cases x <;> simp [State.row,State.vector,w.side,w.coeff]

theorem merge (i j : V) (v : s.Valid M) : View (s.merge i j) (t.merge i j) := by
  have old (k) (p : Needed (s.merge i j) k) : Needed s k := by
    rcases p with off|fix
    · exact .inl (State.merge_off off)
    right
    simp only [State.merge,State.join] at fix
    split at fix
    · rw [← fix]; exact v.shape.fix _
    · exact fix
  refine ⟨?_,?_,w.stamp,w.side,w.coeff,fun k p => w.seen k (old k p),
    fun k p => w.first k (old k p),w.last⟩ <;> simp only [State.merge,State.join,w.tag,w.kind]

include v
theorem parent : s.parent = t.parent := by
  funext j; unfold State.parent
  rw [w.first _ (.inr (v.shape.fix j)),w.tag]

theorem born : s.born = t.born := by
  funext j; unfold State.born; rw [w.parent v,w.rank]

theorem ratio : s.ratio D = t.ratio D := by
  unfold State.ratio; rw [w.row,w.parent v,w.tag]

theorem trial : s.trial D = t.trial D := by
  unfold State.trial; rw [w.ratio v,w.tag]

theorem clash : s.clash D = t.clash D := by
  funext j x; unfold State.clash State.known State.hit
  rw [w.rank,w.trial v,w.row]
  cases x <;> simp only [State.outside,w.tag]

theorem up (i : V) : View (s.up i) (t.up i) := by
  unfold State.up; rw [w.parent v]; exact w.merge _ _ v

theorem resolve (i : V) (a : Option V) : View (s.resolve i a) (t.resolve i a) := by
  simp only [State.resolve,w.rank,w.born v]
  split_ifs <;> first | exact w.up v _ | exact w.merge _ _ v

theorem wake (x : s.starts i) : View (s.wake D i) (t.wake D i) := by
  have old (k) (p : Needed (s.wake D i) k) : Needed s k := by
    rcases p with off|fix
    · exact .inl (v.wake_live x off)
    by_cases e : s.mode k = .off
    · exact .inl e
    exact .inr ((v.no_change x (show s.active k from e)).1.symm.trans fix)
  have g := w.seen _ (.inl (v.star_off x (v.facts.prop.fix i)))
  refine ⟨?_,?_,w.stamp,w.side,w.coeff,fun k p => w.seen k (old k p),
    fun k p => w.first k (old k p),w.last⟩ <;> simp only [State.wake,w.tag,w.kind,g]
end View


end
end FastLDMI.Hunt
