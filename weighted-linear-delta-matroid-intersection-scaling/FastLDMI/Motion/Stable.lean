import FastLDMI.Motion.Power

/-!
# Single-star blocks retain their old hub

A wake-up at a hub keeps its name. A full block created by merging
two names contains at least two distinct old stars. This property
is established for the actual sequence of scan steps.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Scan
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j : V} {a : Option V}

namespace State
def Stable (s : State V K) (D : Data V K) :=
  ∀ i, s.mode i = .full → (∀ j, s.tag j = s.tag i → D.hub j = D.hub i) →
    s.tag i = D.hub i

namespace Stable
variable (v : s.Valid M) (g : s.Stable D)
include v g

theorem wake (e : s.starts i) : (s.wake D i).Stable D := by
  intro j p z
  by_cases a : D.hub j = D.hub i
  · obtain ⟨b,h⟩ := v.new_state a
    rw [h,kindOf] at p
    rw [b,a,keyOf]
    split
    · rfl
    · simp [*] at p
  obtain ⟨b,h⟩ := v.other_state e a
  rw [b]
  apply g j (h.symm.trans p)
  intro k y
  have x : D.hub k ≠ D.hub i := by
    intro d
    have f := v.star_off e d
    have l := (has_tag y).1
    rw [f,h.symm,p] at l; contradiction
  exact z _ (((v.other_state e x).1.trans y).trans b.symm)

theorem merge (e : s.tag i ≠ s.tag j) : (s.merge i j).Stable D := by
  intro k f a
  have d : (s.merge i j).tag k ≠ s.tag j := by
    intro z
    have u := a i (by rw [z]; simp [State.merge,join])
    have b := a j (by rw [z]; simp [State.merge,join])
    exact e (v.star_tag (u.trans b.symm))
  have w : s.tag k ≠ s.tag i := fun q => d (by simp [State.merge,join,q])
  have h : (s.merge i j).tag k = s.tag k := by simp [State.merge,join,w]
  have b : s.mode k = .full := by
    rw [mode,← h]
    rw [mode] at f
    simpa only [State.merge,join,if_neg (show s.tag k ≠ s.tag j from h ▸ d),
      if_neg w] using f
  rw [h]
  exact g k b fun l y => a _ (by simp [State.merge,join,y])

theorem up (e : s.active i) (p : s.touch M i a) (q : M.hot i) (r : s.rank a < s.born i) :
    (s.up i).Stable D := by
  obtain ⟨j,z,_⟩ := v.previous e q p r
  have d := v.prev_out e
  rw [z] at d
  rw [State.up,z]
  exact g.merge v (Ne.symm d)

theorem resolve (e : s.free D i) (x : s.earliest D i a) :
    (s.resolve i a).Stable D := by
  have q := v.clash_hot e x.1
  by_cases lt : s.rank a < s.born i
  · rw [State.resolve,if_pos lt]
    exact g.up v e.active (v.clash_touch x.1) q lt
  obtain ⟨j,rfl,k⟩ := v.inside e x (le_of_not_gt lt)
  have y := (v.eligible (i := j) x.1.1).active
  simp only [State.resolve,if_neg lt,Option.getD_some]
  split
  · exact g.up v e.active (v.touch_move (v.facts.symm k) (v.parent_touch y)) q (by assumption)
  split
  · exact g.up v y (v.touch_move k (v.parent_touch e.active)) (v.facts.heat k q) (by assumption)
  exact g.merge v (i := j) (j := i) x.1.2.1

variable [DecidableEq K]

theorem next (m : s.Next D (some t)) : t.Stable D := by
  cases m with
  | wake i y => exact g.wake v y
  | commit i _ _ => exact g
  | resolve i a y z => exact g.resolve v y.2 z

theorem steps (d : Axis V) (l : List V) : (s.steps D d l).Stable D := by
  induction l generalizing s with
  | nil => exact g
  | cons i l ih =>
    change ((s.advance D d).steps D d l).Stable D
    rcases s.advances D d with z|⟨_,r⟩
    · exact ih (v.advance z).1 (g.next v z)
    rw [r]; exact ih v g

end Stable
end State

theorem stable [DecidableEq K] (u : Proper D) (d : Axis V) : (output d D).Stable D := by
  have g : (initial D).Stable D := fun _ _ _ => rfl
  exact g.steps (initial_valid u.facts) d _

end FastLDMI.Scan
