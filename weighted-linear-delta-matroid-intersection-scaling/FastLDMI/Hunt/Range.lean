import FastLDMI.Motion.Stable
import FastLDMI.Scan.Grade

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

/-- The local component is padded by isolated sleeping singleton stars. -/
structure Range (D : Data V K) (C : Finset V) : Prop where
  closed : ∀ i ∈ C, D.hub i ∈ C
  isolated : ∀ i ∉ C, D.hub i = i
  source : ∀ i ∉ C, D.c i = 0
  row : ∀ i ∉ C, ∀ j, D.B i j = 0

def Local (s : State V K) (C : Finset V) := ∀ i ∉ C, s.mode i = .off

namespace Range
variable (r : Range D C) (v : s.Valid M) (u : Local s C)
include r in
theorem zero (p : i ∉ C) (s : State V K) (a : Option V) : s.row D a i = 0 := by
  cases a with
  | none => exact r.source i p
  | some j => simp [State.row,mulVec,dotProduct,r.row i p]

include r v in
theorem unread (p : i ∉ C) : s.seen i ≠ true := fun e => v.book.contact e (r.zero p s _)

include r v in
theorem start (x : s.starts i) : i ∈ C := by
  by_contra p; exact r.unread v p x.2

include r v u in
theorem outside (p : i ∉ C) : s.tag i = i := (v.shape.off (u i p)).trans (r.isolated i p)

include r v u in
theorem wake (x : s.starts i) : Local (s.wake D i) C := by
  intro j p
  have n : D.hub j ≠ D.hub i := fun e =>
    p (((r.isolated j p).symm.trans e).symm ▸ r.closed i (r.start v x))
  exact (v.other_state x n).2.trans (u _ p)
end Range

namespace Local
variable (u : Local s C)
include u
theorem live (p : s.active i) : i ∈ C := by
  by_contra h; exact p (u i h)

theorem read (v : s.Valid M) (p : 0 < s.stamp i) : i ∈ C := u.live (v.eligible p).active

theorem merge (x : s.active i) (y : s.active j) : Local (s.merge i j) C := by
  intro k p
  have l := u k p
  have ni : s.tag k ≠ s.tag i := fun e => x ((State.has_tag e.symm).1.trans l)
  have nj : s.tag k ≠ s.tag j := fun e => y ((State.has_tag e.symm).1.trans l)
  simpa [State.mode,State.merge,State.join,ni,nj] using l
end Local

theorem up_parts (v : s.Valid M) (x : s.active i) (y : M.hot i)
    (b : s.touch M i a) (lt : s.rank a < s.born i) :
    ∃ j, s.active j ∧ s.tag i ≠ s.tag j ∧ s.up i = s.merge i j := by
  obtain ⟨j,d,_⟩ := v.previous x y b lt
  have q := v.prev x
  have p := v.prev_out x
  rw [d,State.known_some] at q
  rw [d] at p
  exact ⟨j,(v.eligible q).active,Ne.symm p,by rw [State.up,d]; rfl⟩

theorem resolve_parts (v : s.Valid M) (e : s.free D i) (x : s.earliest D i a) :
    ∃ j k, s.active j ∧ s.active k ∧ s.tag j ≠ s.tag k ∧ s.resolve i a = s.merge j k := by
  have hot := v.clash_hot e x.1
  by_cases lt : s.rank a < s.born i
  · obtain ⟨j,h,n,b⟩ := up_parts v e.active hot (v.clash_touch x.1) lt
    exact ⟨i,j,e.active,h,n,by rw [State.resolve,if_pos lt,b]⟩
  obtain ⟨j,rfl,g⟩ := v.inside e x (le_of_not_gt lt)
  have z := (v.eligible (i := j) x.1.1).active
  simp only [State.resolve,if_neg lt,Option.getD_some]
  split
  · obtain ⟨k,p,n,b⟩ := up_parts v e.active hot
      (v.touch_move (v.facts.symm g) (v.parent_touch z)) (by assumption)
    exact ⟨i,k,e.active,p,n,b⟩
  split
  · obtain ⟨k,p,n,b⟩ := up_parts v z (v.facts.heat g hot)
      (v.touch_move g (v.parent_touch e.active)) (by assumption)
    exact ⟨j,k,z,p,n,b⟩
  exact ⟨j,i,z,e.active,x.1.2.1,rfl⟩

theorem Local.next (u : Local s C) (r : Range D C) (v : s.Valid M)
    (e : s.Next D (some t)) : Local t C := by
  cases e with
  | wake i x => exact r.wake v u x
  | commit i x g => exact u
  | resolve i a x g =>
    obtain ⟨j,k,p,l,_,d⟩ := resolve_parts v x.2 g
    rw [d]; exact u.merge p l


end
end FastLDMI.Hunt
