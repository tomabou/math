import FastLDMI.Window.Permit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K} {P : Finset V}
  {i j : V} {φ : K →+* F} {u v : V → F}

namespace Settled
variable (a : Settled M s P)
include a

theorem prop_at (z : s.Silent φ u) (p : i ∈ P) (full : s.mode i = .full) :
    u i = u (s.tag i) * φ (s.label D i) := by
  generalize time : s.last + 1 - s.stamp i = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases e : s.tag i = i
    · have b := a.valid.label_one full
      rw [e] at b
      rw [e,b,map_one,mul_one]
    have k := a.ready p (Or.inr ⟨full,e⟩)
    have r := a.valid.local_col k
    have g := (State.has_tag r).1.trans full
    have y : u (s.side i) = u (s.tag i) * φ (s.label D (s.side i)) := by
      by_cases eq : s.tag (s.side i) = s.side i
      · have b := a.valid.label_one g
        rw [eq] at b
        rw [b,map_one,mul_one,← r,eq]
      have q := a.side i k
      have t := a.ready q (Or.inr ⟨g,eq⟩)
      have l := (a.valid.later k).resolve_left (Nat.ne_of_gt t)
      have b := a.valid.book.bound (some (s.side i))
      rw [State.rank] at b
      rw [← r]
      exact ih _ (by omega) q g rfl
    rw [z.rel k,y,a.valid.label_col k full,map_mul]
    ring

theorem pin (z : s.Silent φ u) (p : i ∈ P) (pin : s.mode i = .pin) : u (D.hub i) = 0 := by
  have q := a.valid.facts.prop.fix i
  have g := (State.has_tag (a.valid.shape.star i)).1.trans pin
  have n := a.ready (a.hub _ p) (Or.inl ⟨g,q⟩)
  have e := z _ n
  rw [(a.valid.pin_side n g).2,lift_unit,dot_unit] at e
  exact e

theorem proportional (z : s.Silent φ u) (full : a.frame.mode i = .full) :
    a.frame.cut i u = u (a.frame.tag i) • a.frame.cut i (lift φ (spare P (s.label D))) := by
  rw [← Frame.cut_smul]
  apply a.frame.cut_eq.mpr
  intro j g
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases p : i ∈ P
  · obtain ⟨q,b⟩ := (a.same p).mp g
    rw [a.mode p] at full
    rw [a.prop_at z q ((State.has_tag b).1.trans full),b]
    simp [frame,limited,p,lift,spare,q]
  obtain rfl := (a.single p).mp g
  simp [frame,limited,p,lift,spare]

theorem incoming (z : s.Silent φ u) (off : ∀ i ∈ P, s.mode i = .off → u i = 0) :
    a.frame.In (lift φ (spare P (s.label D))) u := by
  refine ⟨?_,?_,fun i f => ⟨_,a.proportional z f⟩⟩
  · intro i h
    by_cases p : i ∈ P
    · exact off i p ((a.mode p).symm.trans h)
    rw [a.alone p] at h; contradiction
  intro i h
  by_cases p : i ∈ P
  · rw [limited,if_pos p]; exact a.pin z p ((a.mode p).symm.trans h)
  rw [a.alone p] at h; contradiction

end Settled

end
end FastLDMI.Gliding
