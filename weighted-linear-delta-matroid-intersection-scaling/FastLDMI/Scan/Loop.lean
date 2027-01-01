import FastLDMI.Scan.Resolve
import FastLDMI.Scan.Commit
import FastLDMI.Scan.Wake

/-!
# Specification of a step of the scan

The operational implementation will choose the first index in a fixed
order. Nothing in the progress proof depends on that choice of order.
-/
open Finset Matrix
open scoped Matrix
namespace FastLDMI.Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j : V} {a : Option V}

theorem initial_book (D : Data V K) : (initial D).Book D := by
  constructor
  · rintro (_|i) <;> simp [State.rank,initial]
  · rintro (_|i) (_|j) <;> simp [initial,State.rank]
  · intro i a; cases a <;> simp [initial,State.row]
  · intro i _; exact State.known_none _
  · intro i; simp [initial,State.row]
  · intro i a; cases a <;> simp [initial,State.rank]

theorem initial_valid (m : M.Facts) : (initial D).Valid M := by
  have z (i) : ¬0 < (initial D).stamp i := Nat.lt_irrefl 0
  refine ⟨m,initial_book _,⟨m.prop.fix,m.prop.fix,fun _ => rfl,?_,fun _ => m.prop.fix _,fun _ => rfl⟩,
    fun g => m.star g,?_,?_,fun g => (z _ g).elim,fun g => (z _ g).elim,
    fun g => (z _ g).elim,fun g => (z _ g).elim,fun g => (z _ g).elim,
    fun g => (z _ g).elim⟩
  · intro i e; cases e
  · intro i e; cases e
  · intro i e; exact (e rfl).elim

namespace State

def Finished (D : Data V K) (s : State V K) := (∀ i, ¬s.starts i) ∧ (∀ i, ¬s.waits D i)

structure Closed (M : Model D) (s : State V K) : Prop where
  valid : s.Valid M
  stop : s.Finished D

inductive Next (D : Data V K) (s : State V K) : Option (State V K) → Prop
  | wake (i : V) (h : s.starts i) : Next D s (some (s.wake D i))
  | commit (i : V) (h : s.waits D i) (g : ∀ a, ¬s.clash D i a) : Next D s (some (s.commit D i))
  | resolve (i : V) (a : Option V) (h : s.waits D i) (g : s.earliest D i a) :
      Next D s (some (s.resolve i a))
  | stop (endScan : s.Finished D) : Next D s none

theorem Valid.advance (h : s.Valid M) (e : s.Next D (some t)) :
    t.Valid M ∧ t.fuel < s.fuel := by
  cases e with
  | wake i x => exact ⟨h.wake x,h.wake_fuel x⟩
  | commit i x g => exact ⟨h.commit x g,commit_fuel x⟩
  | resolve i a x g => exact h.resolve x.2 g

omit [DecidableEq K] [Field K] in
theorem fuel_le (s : State V K) : s.fuel ≤ 3 * Fintype.card V := by
  have a := card_le_univ s.todo
  have b := card_le_univ s.asleep
  have c := card_le_univ s.groups
  unfold fuel; omega

namespace Closed
variable (h : s.Closed M)
include h

omit [DecidableEq K] in
theorem off {j : V} (o : s.mode j = .off) (k : s.known a) : s.row D a j = 0 := by
  by_contra hit
  exact h.stop.1 j ⟨o,h.valid.book.recorded k hit⟩

omit [DecidableEq K] in
theorem ready (free : s.free D i) : 0 < s.stamp i :=
  Nat.pos_of_ne_zero fun z => h.stop.2 i ⟨z,free⟩

omit [DecidableEq K] in
theorem certified : 0 < s.stamp i ↔ s.free D i := ⟨h.valid.eligible,h.ready⟩

end Closed
end State
end FastLDMI.Scan
