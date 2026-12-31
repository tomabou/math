import Rank2.Forest.Stored
import Rank2.Forest.CheckThird

/-!
# The charged rows for the exterior tests
Fresh sites supply their two original projected rows. Crossing a
binary size threshold does the same. One representative suffices
for a marked component that has not grown by a factor of two.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Space Charge
open scoped Classical

variable {m p : ℕ} {K I J : Type} [Field K] [Fintype I] [Fintype J]
    {O Y Z : Memory m p} {H : Tracks O Y}
    {C : Mid m K} {R : EntryTable m p K} {u : Probe p K}
    {A : Mid m K} {U : Matrix I (Line m) K} {V : Matrix J (Line m) K}
    {S : Finset Y.nodes} {f : Y.nodes → Z.nodes}

structure Stockpile (H : Tracks O Y) (A : Mid m K) (U : Matrix I (Line m) K) : Prop where
  fresh : ∀ i, O.forest.active i = false → Y.forest.active i = true →
    ∀ j, Spans U (atRow A (i,j))
  tall : ∀ i, rise O Y i = true → ∀ j, Spans U (atRow A (i,j))
  saved : ∀ i ∈ H.banked, Spans U (atRow A (O.forest.inPivot i))

namespace Stockpile

theorem init (O : Memory m p) (A : Mid m K) (U : Matrix I (Line m) K) :
    Stockpile (Tracks.beginAt O) A U := by
  constructor
  · intro i hi he; rw [hi] at he; contradiction
  · intro i hi; simp [rise] at hi
  · simp [Tracks.beginAt]

theorem extend (h : Stockpile H A U) (hc : Carries Y.forest Z.forest f)
    (hL : Tracks.Holds f) (hu : Spans V U)
    (hn : ∀ i, Y.forest.active i = false → Z.forest.active i = true →
      ∀ j, Spans V (atRow A (i,j)))
    (hd : ∀ i, rise Y Z i = true → ∀ j, Spans V (atRow A (i,j)))
    (hs : ∀ i ∈ H.extras S f Z.forest.set, Spans V (atRow A (O.forest.inPivot i))) :
    Stockpile (H.nextAt S hc hL) A V := by
  constructor
  · intro i hi he j
    cases ht : Y.forest.active i
    · exact hn i ht he j
    · exact hu.trans (h.fresh i hi ht j)
  · intro i hi j
    by_cases ht : O.level i < Y.level i
    · exact hu.trans (h.tall i (decide_eq_true ht) j)
    have := (of_decide_eq_true hi : O.level i < Z.level i)
    exact hd i (decide_eq_true (by omega : Y.level i < Z.level i)) j
  · intro i hi
    rcases Finset.mem_union.mp hi with hh | hh
    · exact hu.trans (h.saved i hh)
    · exact hs i hh

def Contained (H : Tracks O Y) (j : Y.nodes) :=
  ∀ i, H.whereAt i = j → i ∈ H.banked

theorem stocked (h : Stockpile H A U) {j : Y.nodes} (hj : Contained H j) :
    Stocked O.forest (Y.forest.set j) A O.forest.inPivot U := by
  constructor
  · intro r hr hh
    exact h.fresh _ hh (Y.cover.inside j _ hr) r.2
  · intro i hi hd
    apply Spans.all_rows
    intro r
    exact h.tall r.val.1 (double_rise r.property (hi _ r.property) hd) r.val.2
  · intro i hi _
    exact h.saved i (hj i (H.of_inside hi))

end Stockpile

theorem Tracks.surrounded (H : Tracks O Y) {j : Y.nodes}
    (hj : Y.forest.selected j = true) {i : O.nodes}
    (hi : Inside (O.forest.set i) (Y.forest.set j)) :
    (O.stamp i).locked = false := by
  have he := H.of_inside hi
  by_contra! hn
  have hl := H.locked i (by simpa using hn)
  rw [he,(Y.free _).mp hj] at hl
  contradiction

end Rank2.Forest
