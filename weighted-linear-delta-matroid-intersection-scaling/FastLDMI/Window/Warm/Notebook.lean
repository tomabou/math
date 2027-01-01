import FastLDMI.Window.Warm.Attach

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

structure Notebook (V K : Type) where
  state : Desk V K
  agenda : Agenda V
  marks : Marks V

structure Front (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (κ n : ℕ) (P R : Finset V)
    (s : State V K) (y : Notebook V K) : Prop where
  book : Booked C z E D κ
  operating : Operating M q c p P R s y.state
  clean : Settled M s P
  good : y.agenda.Good D.hub P R
  pending : ∀ j ∈ R, C.burst j = true
  stage : (C.plan z E).Phase s n P y.marks.slot y.marks.rep

namespace Front
variable {y : Notebook V K}
  (h : Front C z E M q c p κ n P R s y) (α : (C.plan z E).FirstUp n i)
include h

theorem absent (m : n < z.stamp i) : i ∉ P := by
  intro k
  obtain ⟨j,l,x,g⟩ := (h.stage.cover i).mp k
  have e := h.book.offered.only _ l _ g (show z.on i from Nat.lt_of_le_of_lt (Nat.zero_le _) m)
  exact m.not_ge (by rw [e]; exact x)

theorem off (a : C.burst i = false) (x : s.mode i = .off) :
    ∀ j, E.hub j = E.hub i → j ∉ P := by
  intro j e m
  have r := (h.book.same e).trans a
  have v := h.clean.valid.star_tag
    ((h.book.protect _ r).1.trans (e.trans (h.book.protect _ a).1.symm))
  have b := h.operating.region.support j m ((State.has_tag v).1.trans x)
  exact Bool.false_ne_true (r.symm.trans (h.pending _ b))

include α

theorem parent : z.rank (z.via i) ≤ n := by
  have m : z.on i := α.active
  have x := h.book.ordered.earlier _ m i m rfl
  have b := (h.book.ordered.links i m).1
  cases e : z.via i with
  | none => exact h.stage.first
  | some j =>
    rw [e] at x b
    exact (α.past j b x.le).resolve_left (fun z => x.ne (by rw [z];rfl))

theorem far (a : C.burst i = false) (x : s.mode i = .off) :
    (C.plan z E).Distant s i s.last := by
  intro j b k e z
  have t := h.stage.cover.support h.clean (i := j) b.1 e
  exact h.off a x _ z ((h.stage.cover _).mpr t)

end Front

end
end FastLDMI.Gliding
