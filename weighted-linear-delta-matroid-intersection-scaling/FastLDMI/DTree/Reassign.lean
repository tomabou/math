import FastLDMI.DTree.Context
import FastLDMI.DTree.Weight

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The effect of installing a response in a new slot -/

namespace Slots
variable {R : Type} [DecidableEq R] [Fintype R]
    {d w : Finset I} {j : I} {i : Axes T I} {x : Slots T I R}
    {v : Signals g K} {c : Chart g T K R}
    {z : Part g j → K} {idx : Part g j → R} {Z : Mat (Slots T I R) K}


def coordinates (T I : Type) (idx : V → R) : V → Slots T I R := fun i => raw T I (idx i)

theorem Offered.read_set (p : Offered c j idx)
    (a : Heads g) (t : Alt E) (b : Alt B) (F : Matrix T V K) (z : Part g j → K) :
    read a E F B (Slots.set c j z) =
      mixed (fresh T R j) (coordinates T I idx) z (read a E F B c) := by
  let f := fresh T R j
  let q := coordinates T I idx
  let X := read a E F B (Slots.set c j z)
  let Y := mixed f q z (read a E F B c)
  have e := read_alt a t b F c
  have x : Alt X := read_alt a t b F _
  have y : Alt Y := mixed_alt e _ _ _
  have cross (i : Slots T I R) (h : i ≠ f) : X i f = Y i f := by
    dsimp only [Y,X]
    rw [mixed_cross e _ _ _ h,read]
    have v : Slots.set c j z i = c i := Function.update_of_ne h _ _
    have w : Slots.set c j z f = Channel.arm j z := Function.update_self ..
    rw [v,w,Channel.linear]
    refine sum_congr rfl fun k _ => ?_
    simp [q,coordinates,read,p k]
  funext i k
  change X i k = Y i k
  by_cases h : k = f
  · subst k
    by_cases m : i = f
    · subst i; rw [x.diag,y.diag]
    exact cross _ m
  by_cases m : i = f
  · subst i; rw [x.skew,y.skew,cross k h]
  rw [show Y i k = read a E F B c i k from mixed_out _ _ _ _ h m]
  unfold X
  rw [read,read,show Slots.set c j z i = c i from Function.update_of_ne m _ _,
    show Slots.set c j z k = c k from Function.update_of_ne h _ _]

def trial (idx : Part g j → R) (Z : Mat (Slots T I R) K) : Part g j → K :=
  fun i => Z (old T R j) (raw T I (idx i))

omit [DecidableEq V] in
theorem edge (b : Alt Z) (z : Part g j → K) (idx : Part g j → R) :
    Edge (mixed (fresh T R j) (coordinates T I idx) z Z)
      (old T R j) (fresh T R j) ↔ trial idx Z ⬝ᵥ z ≠ 0 := by
  rw [Edge,mixed_cross b _ _ _ (show old T R j ≠ fresh T R j by nofun),dotProduct_comm]
  rfl

theorem install (o : Offered c j idx) (t : Alt E) (b : Alt B)
    (p : Pivot (read a E F B c) (mask T R d w) Z)
    (n : j ∉ w) (z : Part g j → K) :
    Pivot (read a E F B (Slots.set c j z)) (mask T R d w)
      (mixed (fresh T R j) (coordinates T I idx) z Z) := by
  rw [o.read_set a t b]
  exact mixed_pivot p (by simp [n]) (by simp [coordinates]) _

omit [Fintype V] [Fintype I] in
theorem quiet_update (q : Quiet a v d) (k : j ∈ d) (z : Part g j → K) :
    Quiet a (Function.update v j z) d := by
  intro i n
  rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
  exact q _ n

end Slots

end
end FastLDMI.DTree
