import GMP.Time.Search.Each
import GMP.Structures.Auto
import GMP.Graphic.Pivot

/-!
# Moving the smaller member list

The list is held by an owned array reference. No path operation
needs to chase a parent link through the union forest. Every member
of the smaller class is redirected to the physical larger class.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic

abbrev Cells := Array ℕ
abbrev Bags := Array Cells
abbrev MoveState := (ℕ × Cells) × Cells

def elt (a : Cells) (k : ℕ) := a[k]?.getD 0
def items (a : Bags) (k : ℕ) := a[k]?.getD #[]

theorem get_write (a : Cells) (i z j : ℕ) (h : j < a.size) :
    elt (a.setIfInBounds i z) j = if j = i then z else elt a j := by
  by_cases e : j = i
  · subst i; simp [elt,h]
  simp [elt,e,Ne.symm e]

theorem ref_create : Checked Bit (Cost.newArray (Y := ℕ)) := .newArray (.scalar .index)
theorem bag_create : Checked Bit (Cost.newArray (Y := Cells)) := .newArray (.ref (.scalar .index))
theorem ref_push : Checked Bit (Cost.appendCell (Y := ℕ)) := .appendCell (.scalar .index)
theorem bag_push : Checked Bit (Cost.appendCell (Y := Cells)) := .appendCell (.ref (.scalar .index))
theorem bag_swap : Checked Bit (Cost.exchangeCell (Y := Cells)) := .exchangeCell (.ref (.scalar .index))

def moveOne (u : ℕ × MoveState) : Run MoveState :=
  Cost.bind (Cost.edit ((u.1,u.2.1.1,u.2.2),u.2.1.2) u.1 u.2.1.1) fun v =>
  Cost.frame Cost.appendCell ((v.1.2.1,v.2),v.1.2.2,v.1.1)

theorem moveOne_checked : Checked Bit moveOne := by certify_cost [ref_push]

theorem moveOne_eq (x b : ℕ) (r a : Cells) :
    moveOne (x,(b,r),a) = (((b,r.setIfInBounds x b),a.push x),6) := rfl

def transfer (u : Cells × MoveState) : Run MoveState :=
  Cost.bind (Each.run moveOne 0 u) fun v => ret v.2

theorem run_checked : Checked Bit (Each.run moveOne 0) := Each.checked .index moveOne_checked _

theorem transfer_checked : Checked Bit transfer := by certify_cost [run_checked]

def changed (b : ℕ) : List ℕ → Cells → Cells
  | [],r => r
  | x::xs,r => changed b xs (r.setIfInBounds x b)

theorem changed_size (b : ℕ) (xs : List ℕ) (r : Cells) :
    (changed b xs r).size = r.size := by
  induction xs generalizing r <;> simp_all [changed]

theorem changed_get (b : ℕ) (xs : List ℕ) (r : Cells) (j : ℕ) (hj : j < r.size) :
    elt (changed b xs r) j = if j ∈ xs then b else elt r j := by
  induction xs generalizing r with
  | nil => simp [changed]
  | cons x xs ih =>
    rw [changed,ih _ (by simpa),get_write _ _ _ _ hj]
    simp only [List.mem_cons]
    split_ifs <;> tauto

theorem moveAll_eq (b : ℕ) (xs : List ℕ) (r a : Cells) :
    Each.applyAll moveOne xs ((b,r),a) = (((b,changed b xs r),a ++ xs.toArray),7*xs.length) := by
  induction xs generalizing r a with
  | nil => simp [Each.applyAll,ret,changed]
  | cons x xs ih =>
    rw [Each.applyAll,moveOne_eq,Cost.bind]
    dsimp only
    rw [ih,changed]
    have e : a.push x ++ xs.toArray = a ++ (x :: xs).toArray := by
      apply Array.toList_inj.mp
      simp
    simp only [e,List.length_cons,Prod.mk.injEq,true_and]
    omega

theorem transfer_eq (b : ℕ) (s r a : Cells) :
    transfer (s,(b,r),a) = (((b,changed b s.toList r),a ++ s),5+10*s.size) := by
  simp only [transfer,Each.run_eq,moveAll_eq,Cost.bind,ret,Array.toArray_toList,
    Array.length_toList,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Union
