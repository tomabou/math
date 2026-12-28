import GMP.Queries.Tracks.Commit

/-!
# The new date is independent of the storage representation

An append may choose arbitrary rank values outside the range of
tour indices. These choices never affect a future observation.
-/

namespace GMP.Tour

theorem Ordered.agrees {L k : ℕ} {p f g : ℕ → ℕ}
    (a : Ordered L k p f) (b : Ordered L k p g) (i : ℕ) (lt : i < L) : f i = g i := by
  obtain ⟨_,r⟩ := a.order
  obtain ⟨_,s⟩ := b.order
  have eq := r.value (b.bound lt)
  rwa [s.inverse lt] at eq

namespace History

variable {n m t Q bits : ℕ} {s : ℕ → Bool}
  {G : Instance (Fin n) (Fin m)} {rot : ℕ → ℕ} {r r' : Times} {d : Data}

theorem Snapshot.congr (h : Snapshot G Q bits t rot s r d) (start : r' 0 = r 0)
    (eq : ∀ i ≤ t, ∀ x < room n m, r' i x = r i x) :
    Snapshot G Q bits t rot s r' d := by
  refine ⟨h.header,h.base.trans start.symm,h.small,
    ⟨⟨h.ready.valid.size,?_⟩,h.ready.dates,h.ready.space,?_⟩,
    h.now.tree,h.now.rotation,h.now.ordered.replace (eq _ le_rfl)⟩
  · intro i pos stop j hi dv
    obtain ⟨⟨f,g,mv,act⟩,size⟩ := h.ready.valid.done i pos stop j hi dv
    refine ⟨⟨f,g,mv,?_⟩,size⟩
    intro x lt
    rw [eq i stop x lt,eq _ ((Nat.sub_le i _).trans stop) x lt,act x lt]
  intro i stop x lt
  exact (eq i stop x lt).trans_lt (h.ready.bound i stop x lt)

end History

end GMP.Tour
namespace GMP.Queries.Tracks

open GMP.Cost GMP.Tour GMP.Tour.History

variable {n m Q bits t u i z : ℕ}
  {G : Instance (Fin n) (Fin m)} {a b : Ledger G}
  {D : Data} {ids : Array ℕ} {r s : Times}
  {after : ℕ → Bool} {rot : ℕ → ℕ}

namespace Ledger

theorem same_date {c : Ledger G} {u v : Array ℕ} (left : a.Goes b u) (right : a.Goes c v)
    (same : b.tree b.time = c.tree c.time) (present : c.Present Q bits D) :
    b.Present Q bits D := by
  have eq : b.time = c.time := left.time.trans right.time.symm
  have rot : b.rot = c.rot := left.rot.trans right.rot.symm
  have start : b.pos 0 = c.pos 0 := (left.pos 0 (Nat.zero_le _)).trans
    (right.pos 0 (Nat.zero_le _)).symm
  rw [Present,same,eq,rot]
  apply Snapshot.congr present start
  intro i stop x lt
  rcases stop.eq_or_lt with rfl|lt'
  · have p := b.real b.time le_rfl
    rw [same,eq,rot] at p
    exact p.ordered.agrees (c.real _ le_rfl).ordered x lt
  have old : i ≤ a.time := by rw [right.time] at lt'; omega
  rw [left.pos i old,right.pos i old]

end Ledger
end GMP.Queries.Tracks
