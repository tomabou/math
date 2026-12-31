import Rank2.Forest.Recover
import Rank2.Forest.JournalIndex
import Rank2.Forest.Expedition

/-!
# Static description of a successful movement
The requests and retained seals are all determined by the control
labels of the completed searches. A tree may supply both kinds of
request; the sealed certificate takes priority.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Secant Retry
open scoped Classical

structure Journal {m p : ℕ} (Y : Memory m p) where
  starts : Finset (Fin m)
  inner : Finset Y.nodes
  proofAt : ∀ i : inner, Seal (Y.forest.set i.val) (Fin p)
  outer : Finset Y.nodes
  test : ↥outer → StripTest m p

variable {m p : ℕ} {K : Type} [Field K] {Y : Memory m p} {o : Visit Y}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {s : Pointers Y.forest.active p} {r : o.Ticket}

def StripTest.Routed (D B : Support m) (P : Board m p K) (e : StripTest m p) :=
  B e.i = true ∧ B e.j = false ∧ D e.j = true ∧ e.Valid P

namespace Journal

def empty (Y : Memory m p) : Journal Y where
  starts := ∅
  inner := ∅
  proofAt := fun i => (Finset.notMem_empty i.val i.property).elim
  outer := ∅
  test := fun i => (Finset.notMem_empty i.val i.property).elim

def processed (J : Journal Y) := J.inner ∪ J.outer

def assigned (J : Journal Y) (i : Y.nodes) := decide (i ∈ J.processed)

def frozen (J : Journal Y) (i : Y.nodes) := decide (i ∈ J.inner)

def size (J : Journal Y) :=
  J.starts.card + J.processed.card + ∑ i ∈ J.inner, Inner.size Y.forest i

structure Valid (J : Journal Y) (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) :
    Prop where
  selected : ∀ i ∈ J.processed, Y.forest.selected i = true
  new : ∀ i ∈ J.starts, Y.forest.active i = false ∧ ∃ j f, R (i,j) f ≠ 0
  sealed : ∀ i : J.inner, Stamp.Valid (D := Y.forest.active) C R (.inner (J.proofAt i))
  outside : ∀ i : J.outer, (J.test i).Routed Y.forest.active (Y.forest.set i.val)
    (Board.place C R v u)

theorem empty_valid (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) :
    (empty Y).Valid C R v u :=
  ⟨by simp [empty,processed],by simp [empty],
    fun i => (Finset.notMem_empty i.val i.property).elim,
    fun i => (Finset.notMem_empty i.val i.property).elim⟩

theorem count (J : Journal Y) :
    Charge.number J.assigned = J.processed.card := by
  simp [Charge.number,assigned]

theorem amount (J : Journal Y) :
    Charge.mass Y.forest J.frozen = ∑ i ∈ J.inner, Inner.size Y.forest i := by
  unfold Charge.mass
  exact (Finset.sum_subtype (p := fun i => J.frozen i = true) J.inner
    (fun i => by simp [frozen]) (Inner.size Y.forest)).symm

end Journal

namespace Visit

def outgoing (r : o.Ticket) := o.first.outside ∪ r.2.deck.records

theorem message (D : Deck m Y.nodes) (i : Y.nodes) (hi : i ∈ D.records) :
    ∃ u, (i,u) ∈ D.extra := by
  obtain ⟨⟨j,u⟩,hu,hj⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  change j = i at hj
  exact ⟨u,hj ▸ hu⟩

def callFrom (r : o.Ticket) (t : r.2.deck.Lookup) (i : ↥(outgoing r)) : StripTest m p :=
  if hi : i.val ∈ o.first.outside then
    let j := (⟨i.val,hi⟩ : ↥o.first.outside)
    let f := r.1.short.face j
    let c := (o.first.third j).pair.c
    ⟨f.r,f.j,if f.f then c else Board.live,if f.g then c else Board.live,f.mode⟩
  else
    let a := Deck.lookup t i.val ((Finset.mem_union.mp i.property).resolve_left hi)
    ⟨a.i,a.j,Board.live,Board.live,a.mode⟩

def call (r : o.Ticket) (i : ↥(outgoing r)) : StripTest m p :=
  callFrom r r.2.deck.book i

def journalFrom (s : Pointers Y.forest.active p) (r : o.Ticket)
    (t : r.2.deck.Lookup) : Journal Y where
  starts := o.first.starts
  inner := o.reply.chosen
  proofAt := r.1.long.seal (o.columns s)
  outer := outgoing r
  test := callFrom r t

def journal (s : Pointers Y.forest.active p) (r : o.Ticket) : Journal Y :=
  journalFrom s r r.2.deck.book

theorem processed (s : Pointers Y.forest.active p) (r : o.Ticket) :
    (journal s r).processed = o.jobs ∪ r.2.deck.records := by
  change o.reply.chosen ∪ (o.first.outside ∪ r.2.deck.records) =
    o.first.outside ∪ o.reply.chosen ∪ r.2.deck.records
  exact (Finset.union_assoc ..).symm.trans (by rw [Finset.union_comm o.reply.chosen])

end Visit
end Rank2.Forest
