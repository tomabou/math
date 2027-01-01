import FastLDMI.DTree.Reassign

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Correctness of the online exchange protocol

The row queried on the current pivot is precisely an accepting test.
For a successful reply the two-slot exchange yields the next pivot.
-/

namespace Slots
variable {R : Type} [DecidableEq R] [Fintype R]
    {d w : Finset I} {j : I} {i : Axes T I} {x : Slots T I R}
    {v : Signals g K} {c : Chart g T K R}
    {z : Part g j → K} {idx : Part g j → R} {Z : Mat (Slots T I R) K}


structure Valid (a : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (d w : Finset I) (c : Chart g T K R) (v : Signals g K) (Z : Mat (Slots T I R) K) : Prop where
  models : Models c w v
  quiet : Quiet a v d
  ready : IsUnit (table a v E F B).det
  alt : Alt Z
  pivot : Pivot (read a E F B c) (mask T R d w) Z

namespace Valid
variable (u : Valid a E F B d w c v Z) (o : Offered c j idx)
    (t : Alt E) (b : Alt B) (k : j ∈ d) (n : j ∉ w)
include u o t b k n

theorem accept (z : Part g j → K) : trial idx Z ⬝ᵥ z ≠ 0 ↔
    IsUnit (table a (Function.update v j z) E F B).det := by
  have p := install o t b u.pivot n z
  have q := read_alt a t b F (Slots.set c j z)
  have p' := p.reg q (mixed_alt u.alt _ _ _) {old T R j, fresh T R j}
  rw [reg_two (mixed_alt u.alt _ _ _),edge u.alt,switch T R k n,
    (u.models.set z).regular (quiet_update u.quiet k z) t b] at p'
  exact p'

theorem nonzero : trial idx Z ≠ 0 := by
  have g := (u.accept o t b k n (v j)).mpr (by rw [Function.update_eq_self]; exact u.ready)
  intro y; rw [y,zero_dotProduct] at g; contradiction

theorem next (h : trial idx Z ⬝ᵥ z ≠ 0) :
    Valid a E F B d (insert j w) (Slots.set c j z) (Function.update v j z)
      (LDMI.pivot (mixed (fresh T R j) (coordinates T I idx) z Z) (old T R j) (fresh T R j)) := by
  have p := install o t b u.pivot n z
  have x := mixed_alt u.alt (fresh T R j) (coordinates T I idx) z
  refine ⟨u.models.set z,quiet_update u.quiet k z,(u.accept o t b k n z).mp h,x.pivot _ _,?_⟩
  rw [← switch T R k n]
  exact p.comp (pivot_correct x ((edge u.alt z idx).mpr h))

end Valid
end Slots

end
end FastLDMI.DTree
