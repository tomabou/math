import Rank2.Forest.BadgeFace
import Rank2.Forest.Boxes
import Rank2.Forest.Stationary

/-!
# Abstract answers of the projected row tests
The epoch implementation may return an older saved discrepancy. It
need not certify that the freshly projected row is still nonzero.
Only absence must certify a zero row.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit
open scoped Classical

structure Entrance (m p : ℕ) where
  coord : Fin 2
  pair : Badge m p

structure Ray (m p : ℕ) where
  pivot : Line m
  arm : Line m
  old : Bool
  pair : Badge m p

structure Ballot {m p : ℕ} (Y : Memory m p) where
  starts : Finset (Fin m)
  second : ↥starts → Entrance m p
  outside : Finset Y.nodes
  third : ↥outside → Ray m p

variable {m p k : ℕ} {K : Type} [Field K] {Y : Memory m p} {B D : Support m}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K} {P : Board m p K}
    {o : Ballot Y}

def Entrance.Valid (D : Support m) (P : Board m p K) (i : Fin m) (e : Entrance m p) :=
  D i = false ∧ e.pair.Valid D P (pickRow P.C (i,e.coord))

def Ray.Valid (D B : Support m) (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (e : Ray m p) :=
  B e.pivot.1 = true ∧ B e.arm.1 = true ∧ e.pair.Valid D (Board.place C R v u)
    (outsideRow (detector (R*(if e.old then u else v)) e.pivot e.arm) C B)

namespace Ballot

def targets (Y : Memory m p) (k : ℕ) :=
  Finset.univ.filter fun i => Y.forest.selected i ∧ Inner.size Y.forest i ≤ k

def eligible (o : Ballot Y) (k : ℕ) := targets Y k \ o.outside

def pending (o : Ballot Y) (single : Bool) (k : ℕ) :=
  if single ∧ (o.starts.Nonempty ∨ o.outside.Nonempty) then ∅ else o.eligible k

structure Valid (o : Ballot Y) (k : ℕ) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) : Prop where
  second : ∀ i, (o.second i).Valid Y.forest.active (Board.place C R v u) i.val
  idle : ∀ i, Y.forest.active i = false → i ∉ o.starts →
    ∀ j q, (C * Y.forest.Q C (R*v)) (i,j) q = 0
  tested : o.outside ⊆ targets Y k
  third : ∀ i, (o.third i).Valid Y.forest.active (Y.forest.set i.val) C R v u
  closed : ∀ i : Y.forest.Chosen, Inner.size Y.forest i ≤ k → i.val ∉ o.outside →
    Y.forest.exteriorTable C (R*v) i = 0

theorem target {i : Y.nodes} :
    i ∈ targets Y k ↔ Y.forest.selected i = true ∧ Inner.size Y.forest i ≤ k := by
  simp [targets]

theorem pending_sub (o : Ballot Y) (single : Bool) (k : ℕ) :
    o.pending single k ⊆ o.eligible k := by
  unfold pending
  split
  · exact Finset.empty_subset _
  · exact Finset.Subset.refl _

theorem pending_target (o : Ballot Y) (single : Bool) (k : ℕ) :
    o.pending single k ⊆ targets Y k :=
  (o.pending_sub _ _).trans Finset.sdiff_subset

theorem Valid.price (ho : o.Valid k C R v u) :
    o.starts.card ≤ m ∧ o.outside.card ≤ m := by
  constructor
  · simpa using Finset.card_le_univ o.starts
  · exact (Finset.card_le_card ho.tested).trans ((Finset.card_le_univ _).trans
      (Y.cover.bound.trans (Charge.count_le _)))

theorem Valid.silent (ho : o.Valid k C R v u) :
    count (Y.forest.tested C (R*v)).blocked ≤ o.starts.card := by
  refine Finset.card_le_card fun i hi => by
    obtain ⟨ha,j,q,hq⟩ := Atlas.marked_entry (Finset.mem_filter.mp hi).2
    exact by_contra fun hm => hq (ho.idle i ha hm j q)

theorem Valid.second_clear (ho : o.Valid k C R v u) (hp : Y.Prepared C R v)
    (he : o.starts = ∅) : mask Y.forest.passive K * C * Y.forest.Q C (R*v) = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨i,j⟩ q
  rw [mask_mul]
  split
  · next hi => exact ho.idle i (hp.valid.passive _ hi) (by simp [he]) _ _
  · rfl

end Ballot
end Rank2.Forest
