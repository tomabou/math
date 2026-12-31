import Rank2.Forest.Recorded

/-!
# Interface to the numerical update
A flight is the control state passed to the movement routines. The
point itself is an array. The journal is checked at any aligned
endpoint and therefore also at explicitly materialized endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Retry
open scoped Classical

structure Flight {m p : ℕ} (Y : Memory m p) where
  ledger : Journal Y
  scale : ℕ
  changes : Finset Y.nodes
  scope : Support m

variable {m p k d c t : ℕ} {K : Type} [Field K] {A : Wire}
    {Y : Memory m p} {o : Visit Y} {single : Bool} {r : o.Ticket}
    {C C' : Mid m K} {R R' : EntryTable m p K} {v u : Probe p K}
    {g : Gauge K} {x y : Fin m → K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)} {z : Fin d → K}
    {hd : 15 ≤ d} {s : Pointers Y.forest.active p}
    {l : List (Test (Key m (Channel p) Unit))}

namespace Flight

structure Movement (e : Flight Y) (C C' : Mid m K)
    (R R' : EntryTable m p K) (v u : Probe p K)
    (l : List (Test (Key m (Channel p) Unit))) : Prop where
  recorded : e.ledger.Valid C' R' v u
  old : Clear (Board.place C' R' v u).read l
  stable : ∀ i, Y.forest.selected i = true → i ∉ e.changes →
    Similar (Y.forest.tree i) C C' (R*v) (R'*v)

structure Valid (e : Flight Y) (g : Gauge K) (c : ℕ)
    (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (l : List (Test (Key m (Channel p) Unit)))
    (x y : Fin m → K) : Prop where
  narrow : count e.scope ≤ e.scale
  few : e.changes.card ≤ 2*e.scale
  paid : e.scale ≤ 24240*e.ledger.size
  bounded : e.scale ≤ 72712*m
  unit : e.ledger.size ≤ 3*e.scale
  scope : Within e.scope x y
  fresh : ∀ i, height g (y i) ≤ max c (height g (x i))
  move : ∃ S, Transfer.Resolves C (Pencil.scales (y-x)) S
  result : ∀ C' R', Aligned (Board.place C R v u) x (Board.place C' R' v u) y →
    e.Movement C C' R R' v u l

end Flight

namespace Visit

def flightFrom (s : Pointers Y.forest.active p) (r : o.Ticket)
    (t : r.2.deck.Lookup) : Flight Y :=
  ⟨journalFrom s r t,r.2.last,r.2.changes,r.2.deck.scope⟩

def flight (s : Pointers Y.forest.active p) (r : o.Ticket) : Flight Y :=
  flightFrom s r r.2.deck.book

theorem basic_le (s : Pointers Y.forest.active p) (r : o.Ticket) :
    o.demand + o.volume ≤ (journal s r).size := by
  rw [Journal.size,processed]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Finset.card_le_card Finset.subset_union_left) _) _

theorem ledger_bounds (s : Pointers Y.forest.active p) (r : o.Ticket) :
    r.2.deck.records.card ≤ (journal s r).size ∧
      (journal s r).size ≤ o.demand + o.volume + r.2.deck.records.card := by
  rw [Journal.size,processed]
  have hm := Finset.card_le_card
    (show r.2.deck.records ⊆ o.jobs ∪ r.2.deck.records from Finset.subset_union_right)
  have hl := Finset.card_union_le o.jobs r.2.deck.records
  change _ ≤ o.first.starts.card + _ + o.volume ∧
    o.first.starts.card + _ + o.volume ≤ o.first.starts.card + o.jobs.card + _ + _
  omega

theorem Outcome.flight_valid (h : o.Outcome s g t hd z C R v u x l Z q r y)
    (ho : o.Valid single k C R v u) (hz : Stage.Bounded g c z) :
    (flight s r).Valid g c C R v u l x y := by
  have he := h.2
  have ht := he.accepted
  have hn := he.last.le
  have hk := (Finset.card_le_univ r.2.deck.records).trans (Y.cover.bound.trans (Charge.count_le _))
  have hj := h.2.ge
  have hc := basic_le s r
  have hb := ledger_bounds s r
  have hf := he.accepted.few
  have hr : r.2.deck.records.card ≤ 2*r.2.last :=
    (Finset.card_le_card (show r.2.deck.records ⊆ r.2.changes from
      fun _ hi => (he.registered hi).2)).trans hf
  refine ⟨he.support,hf,?_,?_,?_,ht.offer.scope,he.fresh hz,?_,?_⟩
  · change r.2.last ≤ 24240*(journal s r).size
    unfold scale at hn
    omega
  · exact hn.trans (by have := o.scale_le; omega)
  · change (journal s r).size ≤ 3*r.2.last
    unfold scale at hj
    omega
  · obtain ⟨_,⟨S,hS,_⟩,_⟩ := ht.offer.endpoint
    exact ⟨S,hS⟩
  intro C' R' ha
  refine ⟨h.journal_valid ho ha,(h.clear ha).1,?_⟩
  intro i hi hn
  simpa only [Board.core,Board.current] using ht.same _ ha i hi hn

end Visit
end Rank2.Forest
