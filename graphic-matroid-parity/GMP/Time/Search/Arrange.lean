import GMP.Time.Search.Volume

/-!
# Choosing the destination of a union

The label at the representative of the first argument survives,
regardless of which side has fewer members.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic

def order (z : Work) : Run Data :=
  Cost.bind (Cost.size z.2.2.1) fun a =>
  Cost.bind (Cost.size z.2.2.2) fun b =>
  branch (Cost.le a b)
    (fun _ => gather ((z.1.2.1,z.1.2.2),z.2.1,z.2.2.1,z.2.2.2))
    (fun _ => gather ((z.1.1,z.1.2.2),z.2.1,z.2.2.2,z.2.2.1))

theorem order_checked : Checked Bit order := by certify_cost [gather_checked]

abbrev Ticket := (ℕ × ℕ × ℕ) × Data

def arrange (z : Ticket) : Run Data :=
  Cost.bind (openBags z) order

theorem arrange_checked : Checked Bit arrange := by
  unfold arrange
  certify_cost [openBags_checked,order_checked]

variable {d : Data} {N i j k x y z : ℕ}

theorem arrange_eq (v : Valid d N) (hi : i < N) (hj : j < N) (ne : i ≠ j) (k : ℕ) :
    arrange ((i,j,k),d) =
      if d.count i ≤ d.count j then (shift d i j k,42+10*d.count i)
      else (shift d j i k,42+10*d.count j) := by
  have hi' : i < d.bags.size := v.bags.symm ▸ hi
  have hj' : j < d.bags.size := v.bags.symm ▸ hj
  have hi'' : i < (loose d i j).bags.size := by
    simp only [loose,Data.bags,Array.size_setIfInBounds]; exact hi'
  have hj'' : j < (loose d i j).bags.size := by
    simp only [loose,Data.bags,Array.size_setIfInBounds]; exact hj'
  simp only [arrange,openBags_eq _ _ _ _ hi' hj' ne,Cost.bind,order,Cost.size,branch,
    Cost.le,decide_eq_true_eq]
  by_cases h : (d.bag i).size ≤ (d.bag j).size
  · rw [ite_eq_left h,gather_eq _ _ _ _ _ hj'',ite_eq_left (show d.count i ≤ d.count j from h)]
    simp only [shift,Data.count,Prod.mk.injEq,true_and]
    omega
  rw [ite_eq_right h,gather_eq _ _ _ _ _ hi'',loose_comm d ne,ite_eq_right (show ¬ d.count i ≤ d.count j from h)]
  simp only [shift,Data.count,Prod.mk.injEq,true_and]
  omega

structure Bound (d : Data) (N i j k : ℕ) (u : Run Data) : Prop where
  valid : Valid u.1 N
  name : ∀ x < N, u.1.root x =
    if d.rep x = i ∨ d.rep x = j then k else d.root x
  cost : u.2 + potential u.1 N ≤ 42 + potential d N

theorem arranged (v : Valid d N) (hi : i < N) (hj : j < N) (ne : i ≠ j)
    (hk : k < N) (inClass : d.rep k = i) :
    Bound d N i j k (arrange ((i,j,k),d)) := by
  rw [arrange_eq v hi hj ne]
  split
  · next le =>
    have valid := shift_valid v hi hj ne hk (.inl inClass)
    have charge := pay v hi hj le valid
    exact ⟨valid,fun _ h => shift_root v hi hj _ h,by dsimp only; omega⟩
  · next gt =>
    have valid := shift_valid v hj hi ne.symm hk (.inr inClass)
    have charge := pay v hj hi (Nat.le_of_not_ge gt) valid
    refine ⟨valid,?_,by dsimp only; omega⟩
    intro x h
    rw [shift_root v hj hi _ h]; split_ifs <;> tauto

end GMP.Search.Union
