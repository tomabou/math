import FastLDMI.DTree.Initial

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # An ambient table of ports

A channel denotes either an external terminal, a child's hub, or an
arbitrary response of a single child. It is used here only to state
the underlying bilinear identities. The actual table stores a finite
list of active channels, with separate slots for proposed updates.
-/

inductive Channel (g : V → I) (T K : Type) where
  | pole (t : T)
  | hub (j : I)
  | arm (j : I) (v : Part g j → K)

namespace Channel

variable {j k : I}

def dir (a : Heads g) (j : I) (w : Part g j → K) : V → K :=
  loneV g j (away (a j) w)

def core (K : Type) [Field K] (a : Heads g) (j : I) : V → K :=
  loneV g j (Star.unitVec K (a j))

def pinAt (a : Heads g) : Channel g T K → V → K
  | pole _ => 0
  | hub j => core K a j
  | arm j v => dir a j v

def bump (a : Heads g) : Channel g T K → Channel g T K → K
  | hub j, arm k w => if j = k then w (a k) else 0
  | _, _ => 0

def pair (a : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (x y : Channel g T K) : K :=
  (match x,y with
  | pole j, pole k => E j k
  | pole j, _ => F j ⬝ᵥ pinAt a y
  | _, pole k => -(F k ⬝ᵥ pinAt a x)
  | _, _ => -(pinAt a x ⬝ᵥ B *ᵥ pinAt a y)) - bump a x y + bump a y x

def liftSignal (v : Signals g K) : Axes T I → Channel g T K
  | inl t => .pole t
  | inr (inl j) => .hub j
  | inr (inr j) => .arm j (v j)

omit [Fintype V] [Fintype I] in
theorem core_unit (a : Heads g) (j : I) : core K a j = Star.unitVec K (a j).val := by
  ext i
  by_cases h : g i = j
  · simp [core,loneV,h,Star.unitVec,Pi.single_apply,Subtype.ext_iff]
  have n : i ≠ (a j).val := fun e => h (by rw [e,(a j).property])
  simp [core,loneV,h,n]

omit [Fintype I] [DecidableEq T] [Fintype T] in
theorem alt (a : Heads g) (e : Alt E) (b : Alt B) (F : Matrix T V K) :
    Alt (pair a E F B) := by
  constructor
  · intro x
    cases x <;> simp [pair,bump,e.diag,Star.alternating b]
  intro x y
  cases x <;> cases y <;> simp only [pair,bump]  <;>
    first | (rw [Star.alternate b]; ring) | (rw [e.skew]; ring) | ring

omit [Fintype I] [DecidableEq T] [Fintype T] in
theorem zero (a : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (j : I) (x : Channel g T K) : pair a E F B x (.arm j 0) = 0 := by
  have d : dir a j (0 : Part g j → K) = 0 := by
    ext i; simp [dir,loneV,away]
  cases x <;> simp [pair,bump,pinAt,d]

omit [Fintype V] [Fintype I] [Fintype T] [DecidableEq T] in
theorem pin_row (a : Heads g) (v : Signals g K) (j : I ⊕ I) :
    (pin a v)ᵀ j = pinAt a (liftSignal (T:=T) v (inr j)) := by
  cases j <;> rfl

omit [Fintype I] [DecidableEq T] [Fintype T] in
theorem table_pair (a : Heads g) (v : Signals g K) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (x y : Axes T I) :
    table a v E F B x y = pair a E F B (liftSignal v x) (liftSignal v y) := by
  have q (i : I ⊕ I) (j : I ⊕ I) :
      ((pin a v)ᵀ * B * pin a v) i j = (pin a v)ᵀ i ⬝ᵥ B *ᵥ (pin a v)ᵀ j := by
    rw [dotProduct_mulVec]
    rfl
  rcases x with x|x <;> rcases y with y|y
  · simp [table,pair,liftSignal,bump]
  · change F x ⬝ᵥ (pin a v)ᵀ y = _
    rw [pin_row (T:=T)]
    cases y <;> simp [pair,liftSignal,bump]
  · change -(F y ⬝ᵥ (pin a v)ᵀ x) = _
    rw [pin_row (T:=T)]
    cases x <;> simp [pair,liftSignal,bump]
  change -(((pin a v)ᵀ * B * pin a v) x y) - hinge a v x y = _
  rw [q,pin_row (T:=T),pin_row (T:=T)]
  rcases x with x|x <;> rcases y with y|y <;>
    by_cases h : x = y <;> simp [hinge,pair,liftSignal,bump,h,Ne.symm]
  subst y; rfl

end Channel

end
end FastLDMI.DTree
