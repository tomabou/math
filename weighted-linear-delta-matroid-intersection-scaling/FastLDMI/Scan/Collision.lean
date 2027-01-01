import FastLDMI.Scan.Gate

/-!
# Candidate correction and collisions

A first collision before the current parent permits a move up the
candidate's branch. A later collision is internal to a true component.
In that case the branch with the later parent may move up, or equal
parents allow a direct merge.
-/
open Matrix
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {a b : Option V}
  {i j k : V} {v : V → K}

theorem trial_dot (D : Data V K) (s : State V K) (i : V) (v : V → K) :
    v ⬝ᵥ s.trial D i = v i - s.ratio D i * v (s.tag i) := by
  rw [trial,col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,smul_eq_mul]

namespace Valid
variable (h : s.Valid M)
include h

theorem parent_zero (e : s.active i) : s.hit D i (s.parent i) = 0 := by
  rw [hit,trial_dot,ratio,div_mul_cancel₀ _ (h.label_touch e),sub_self]

theorem cold_out (cold : ¬ M.hot i) (e : s.outside i a) : away M i a := by
  rcases a with _|j
  · trivial
  · exact fun g => e (h.star_tag (h.facts.cold g cold).symm)

theorem cold_hub (cold : ¬ M.hot i) (e : s.free D i) : D.hub i = i := by
  rcases e with ⟨_,e⟩|⟨f,_⟩
  · exact e
  · exact (cold (h.live f)).elim

theorem cold_trial (cold : ¬ M.hot i) (e : s.free D i) :
    s.trial D i = unitVec K i := by
  have x := h.external (h.prev e.active) (h.cold_out cold (h.prev_out e.active))
  have u := h.facts.freeze cold x
  rw [h.cold_hub cold e] at u
  rw [trial,col,ratio,u,zero_div,zero_smul,sub_zero]

theorem cold_good (cold : ¬ M.hot i) (e : s.free D i) : M.good (s.trial D i) := by
  have x := h.external (h.prev e.active) (h.cold_out cold (h.prev_out e.active))
  have t := h.key i
  have k := h.facts.pin (mt (h.facts.heat (h.facts.symm t)) cold)
    (h.facts.external t x) (h.label_touch e.active)
  rw [← h.facts.cold t cold,h.cold_hub cold e] at k
  rwa [h.cold_trial cold e]

theorem no_collision (e : s.free D i) (g : ∀ a, ¬s.clash D i a) :
    M.good (s.trial D i) := by
  by_cases hot : M.hot i
  · obtain ⟨a,t⟩ := h.gate_exists e.active
    apply (h.gate_read t hot (h.trial_within _)).mpr
    by_contra bad
    exact g a ⟨t.1.1,h.true_out (h.gate_out t),bad⟩
  · exact h.cold_good hot e

theorem clash_hot (e : s.free D i) (x : s.clash D i a) : M.hot i := by
  by_contra cold
  have r := h.facts.freeze cold (h.external x.1 (h.cold_out cold x.2.1))
  rw [h.cold_hub cold e] at r
  exact x.2.2 (by rw [hit,h.cold_trial cold e,dot_unit,r])

theorem not_parent (e : s.free D i) (x : s.clash D i a) : s.rank a ≠ s.born i := by
  intro f
  have eq := h.book.unique x.1 (h.prev e.active) f
  exact x.2.2 (eq.symm ▸ h.parent_zero e.active)

theorem clash_touch (x : s.clash D i a) : s.touch M i a :=
  touch_of (h.trial_within _) x.1 x.2.2

theorem inside (e : s.free D i) (x : s.earliest D i a) (gt : s.born i ≤ s.rank a) :
    ∃ j, a = some j ∧ M.near i j := by
  have lt : s.born i < s.rank a := lt_of_le_of_ne gt (h.not_parent e x.1).symm
  obtain ⟨u,g⟩ := h.gate_exists e.active
  have hot := h.clash_hot e x.1
  have z : ¬away M i a := by
    intro ext
    have q := h.gate_detect g hot (h.trial_within _) x.1.1 ext x.1.2.2
    exact lt.not_ge (le_trans (x.2 _ ⟨g.1.1,h.true_out (h.gate_out g),q⟩)
      (h.gate_le g (h.facts.reflex _) e.active))
  rcases a with _|j
  · exact (z trivial).elim
  · exact ⟨j,rfl,not_not.mp z⟩

end Valid
end FastLDMI.Scan.State
