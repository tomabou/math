import Rank2.Forest.Journal

/-!
# Retaining every claim at an accepted endpoint
A final batch can differ from every individual proposal. Its guard
list alone supplies all the requested conclusions.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Visit
open Internal Circuit Micro Retry Job
open scoped Classical

variable {m p k d t : ℕ} {K : Type} [Field K] {A : Wire}
    {Y : Memory m p} {o : Visit Y} {single : Bool} {r : o.Ticket}
    {C C' : Mid m K} {R R' : EntryTable m p K} {v u : Probe p K}
    {g : Gauge K} {x y : Fin m → K} {Q : Board m p K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)} {z : Fin d → K}
    {hd : 15 ≤ d} {s : Pointers Y.forest.active p}
    {l : List (Test (Key m (Channel p) Unit))}

namespace Outcome

theorem clear (h : o.Outcome s g t hd z C R v u x l Z q r y)
    (ha : Aligned (Board.place C R v u) x Q y) :
    Clear Q.read l ∧ Clear Q.read (tests (r.1.short.jobs hd Z q.center)) ∧
    Clear Q.read (tests (r.1.long.jobs (o.columns s) q.center)) := by
  have he := h.2.accepted.clear ha
  rwa [Book.jobs,tests_append,tests_copy,clear_append,clear_append] at he

theorem started (h : o.Outcome s g t hd z C R v u x l Z q r y)
    (ha : Aligned (Board.place C R v u) x (Board.place C' R' v u) y)
    (i : o.first.starts) : ∃ j f, R' (i.val,j) f ≠ 0 := by
  let e := (o.first.second i).pair
  let j := (o.first.second i).coord
  have he := Ballot.Answers.requests (h.clear ha).2.1 (.inl i)
  change (entry (i.val,j) e.c).value (Board.place C' R' v u).read ≠ 0 at he
  rw [entry_value] at he
  have hp : Duo.probe (Board.place C' R' v u) e.c (i.val,j) () ≠ 0 := he
  rw [Board.mixture] at hp
  by_contra! hz
  exact hp (by simp [Matrix.mul_apply,hz])

theorem routed (h : o.Outcome s g t hd z C R v u x l Z q r y)
    (ha : Aligned (Board.place C R v u) x Q y)
    (i : ↥(outgoing r)) :
    (call r i).Routed Y.forest.active (Y.forest.set i.val) Q := by
  unfold call callFrom
  split
  · next hi =>
    let j : o.first.outside := ⟨i.val,hi⟩
    have he := h.1.2 j
    exact ⟨he.onTree.first,he.onTree.outer,he.other,
      Ballot.Answers.requests (h.clear ha).2.1 (.inr j)⟩
  · next hi =>
    have hm := Deck.lookup_mem r.2.deck i.val ((Finset.mem_union.mp i.property).resolve_left hi)
    have hv := h.2.accepted.deck.valid _ hm
    refine ⟨hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
    have ht := h.2.accepted.exposed ha hm
    rw [Secant.Signal.rule,Test.value_single] at ht
    exact ht

theorem journal_valid (h : o.Outcome s g t hd z C R v u x l Z q r y)
    (ho : o.Valid single k C R v u)
    (ha : Aligned (Board.place C R v u) x (Board.place C' R' v u) y) :
    (journal s r).Valid C' R' v u := by
  refine ⟨?_,?_,?_,h.routed ha⟩
  · rw [processed]
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ho.assigned i hi
    · exact (h.2.registered hi).1
  · intro i hi
    exact ⟨(ho.tables.second ⟨i,hi⟩).1,h.started ha ⟨i,hi⟩⟩
  · exact Inner.Storage.valid (h.clear ha).2.2

end Outcome
end Rank2.Forest.Visit
