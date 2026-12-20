import LDMI.Det
import LDMI.Parity

/-! Public optimization problem. The matrix ground types tag public and
private positions, and success always contains both private witnesses. -/

open Finset
open scoped symmDiff
namespace LDMI

abbrev Triple (E X Y : Type*) := Finset E × Finset X × Finset Y

structure Input (E X Y K W : Type*) where
  left : Mat (E ⊕ X) K
  tl : Finset (E ⊕ X)
  right : Mat (E ⊕ Y) K
  tr : Finset (E ⊕ Y)
  w : E → W

namespace Input

variable {E X Y K W : Type*} [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  [Fintype E] [Fintype X] [Fintype Y] [Field K] [Field W] [LinearOrder W]
  [IsStrictOrderedRing W]
  (I : Input E X Y K W)

def Good := Alt I.left ∧ Alt I.right

def Feasible (u : Triple E X Y) : Prop :=
  (principal I.left (u.1.disjSum u.2.1 ∆ I.tl)).det ≠ 0 ∧
  (principal I.right (u.1.disjSum u.2.2 ∆ I.tr)).det ≠ 0

def value (u : Triple E X Y) := ∑ i ∈ u.1, I.w i

def Spec : Option (Triple E X Y) → Prop
  | some u => I.Feasible u ∧ ∀ v, I.Feasible v → I.value v ≤ I.value u
  | none => ¬∃ u, I.Feasible u

def pos := univ.filter fun i => 0 < I.w i
def price (i : E) := if 0 < I.w i then I.w i else -I.w i
def ul := I.tl.toLeft ∆ I.pos
def ur := I.tr.toLeft ∆ I.pos

def toggle (u : Triple E X Y) : Triple E X Y :=
  (u.1 ∆ I.pos, u.2.1 ∆ I.tl.toRight, u.2.2 ∆ I.tr.toRight)

def Tests (u : Triple E X Y) : Prop :=
  Reg I.left ((u.1 ∆ I.ul).disjSum u.2.1) ∧
  Reg I.right ((u.1 ∆ I.ur).disjSum u.2.2)

set_option linter.unusedSectionVars false

@[simp] theorem toggle_toggle (u : Triple E X Y) : I.toggle (I.toggle u) = u := by
  simp [toggle]

private theorem adjust {Z : Type*} [DecidableEq Z] (P : Finset E) (R : Finset Z)
    (T : Finset (E ⊕ Z)) :
    (P ∆ I.pos).disjSum (R ∆ T.toRight) ∆ T = (P ∆ (T.toLeft ∆ I.pos)).disjSum R := by
  ext i
  cases i <;> simp only [mem_symmDiff,inl_mem_disjSum,inr_mem_disjSum,mem_toLeft,mem_toRight] <;>
    grind

theorem test_iff (u : Triple E X Y) : I.Tests u ↔ I.Feasible (I.toggle u) := by
  simp only [Tests,Feasible,toggle,← reg_det,adjust,ul,ur]

theorem price_nn (i : E) : 0 ≤ I.price i := by
  unfold price
  split
  · exact le_of_lt ‹_›
  · exact neg_nonneg.mpr (le_of_not_gt ‹_›)

theorem loss (u : Triple E X Y) :
    (∑ i ∈ u.1, I.price i) = (∑ i ∈ I.pos, I.w i) - I.value (I.toggle u) := by
  have e : ∀ i, I.price i = -change I.pos I.w i := by
    intro i
    by_cases he : 0 < I.w i <;> simp [price,change,pos,he]
  simp only [e, sum_neg_distrib, sum_change, neg_sub, value, toggle]
  rw [symmDiff_comm I.pos]

end Input
end LDMI
