import FastLDMI.Window.Warm.Notebook

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}

namespace Front
variable (h : Front C z E M q c p κ n P R s y) (α : (C.plan z E).FirstUp n i)
include h

theorem tag_quiet (u : s.mode i = .pin) (w : 0 < s.stamp j) :
    s.readout (unitVec K (s.tag i)) j = 0 := by
  have x : j ≠ s.tag i := fun e => (h.clean.valid.passive i).not_gt (e ▸ w)
  by_cases e : s.side j = s.tag i
  · have p : s.mode j = .pin := by
      rw [(State.has_tag (h.clean.valid.local_col w)).1.symm,e,State.mode,
        h.clean.valid.shape.fix]; exact u
    have y := h.clean.valid.shape.unmoved (i := j) (by rw [p];simp)
    simp [State.readout,unitVec,x,y]
  simp [State.readout,unitVec,x,e]

include α

theorem old_parent (a : C.burst i = false) (x : s.mode i = .off) :
    s.starts (z.target i) ∧
    Desk.record s (z.target i) = some (Roster.rep y.marks.rep (z.via i)) := by
  have b : z.on i := α.active
  have r := h.book.ordered.assigned _ b
  have same := h.book.protect _ ((h.book.same r).trans a)
  have y₀ : (C.plan z E).read i (z.target i) = 0 := by
    rw [h.book.clean a b]
    have k : z.target i ≠ i := by
      intro k; exact h.book.ordered.passive _ b (k.symm ▸ b)
    simp [unitVec,k]
  have v : z.target i ∈ C.grants z i := by simp [Clerk.couple _ z a]
  have u := h.book.ready.contact (i := i) b (y := z.target i) v (h.far α a x)
    (by rw [y₀,zero_mul])
  rw [y₀] at u
  have t := h.book.ordered.changed b h.book.opens (C.grants z) (h.parent α)
  have m := h.book.ready.passive h.stage.toStage h.clean.valid u t
  refine ⟨⟨?_,m.1⟩,?_⟩
  · exact (State.has_tag (h.clean.valid.star_tag
      (same.1.trans (r.trans (h.book.protect _ a).1.symm)))).1.trans x
  rw [Desk.record,if_pos m.1,m.2]

theorem nonpin (a : C.burst i = false) (l : E.hub i ≠ i) :
    s.mode i ≠ .pin := by
  intro x
  have v := h.clean.valid
  have w : E.hub (s.tag i) = E.hub i := by
    rw [← h.book.outward (s.tag i),v.shape.alone x,h.book.outward]
  have b := (h.book.same w).trans a
  have p := h.operating.region.active i (by simp [State.active,x])
  obtain ⟨k,m,n₀,u⟩ := (h.stage.cover _).mp p
  have g : E.hub k = E.hub i := (h.book.offered.owned _ m _ u).symm.trans w
  have e := (h.book.same g).trans a
  have r : s.tag i ∈ C.grants z k := u
  rw [Clerk.couple _ _ e] at r
  rcases mem_insert.mp r with d|t
  · have j := h.stage.hit _ m n₀
    rw [h.book.clean e m,← d] at j
    have j₁ := h.stage.live _ m n₀
    rw [← d] at j₁
    exact j (h.tag_quiet x j₁)
  have j := (h.book.ordered.mother (i := i) α.active _ m g).2
  have c := (h.book.ordered.cell i α.active).resolve_left l
  exact (v.shape.pin x).1 ((mem_singleton.mp t).trans
    (j.trans (c.symm.trans (h.book.protect _ a).1.symm)))

end Front

end
end FastLDMI.Gliding
