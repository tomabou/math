import GMP.Time.Search.MiniTags

/-!
# A sensor for two rows sharing an attribute
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

variable {E : Type} {P : Allows E} {F G : Attribute E}
  (f : Tags E P F) (g : Tags E P G)

abbrev Traits := ℕ × ℕ

def observe (z : Input E Traits) : Run (Kit × State Traits) :=
  let t := z.1.1
  let p := z.1.2.1
  let n := z.2.2.1
  let e := z.2.2.2
  Cost.bind (f.row e) fun x =>
  Cost.bind (g.row e) fun y =>
  Cost.bind (addRow (t,p.1,n,x)) fun a =>
  Cost.bind (addRow (t,p.2,n,y)) fun b =>
  Cost.bind (reverse (t,b)) fun u =>
  Cost.bind (times (t,a,u)) fun c =>
  ret (t,(a,b),c)

theorem observe_checked : Checked Bit (observe f g) := by
  certify_cost [f.check,g.check,addRow_expr,reverse_expr,times_expr]

theorem observe_price (z : Input E Traits) :
    (observe f g z).2 ≤ f.cost + g.cost + 58 := by
  simp only [observe,Cost.bind,ret,addRow_cost,reverse_cost,times_cost]
  have := f.price z.2.2.2
  have := g.price z.2.2.2
  omega

def Tags.sensor (se : Scalar Bit E) : Sensor E Traits P (shares F G) where
  scalar := se
  cell := .scalar (.pair .index .index)
  fresh := fun _ => ret ((0,0),0)
  add := observe f g
  checkedFresh := by certify_cost
  checkedAdd := observe_checked f g
  price := f.cost+g.cost+58
  ok k n z b :=
    (∀ i < n, P k (z i)) ∧ Represents k b.1.1 (tableRows n z F) ∧
      Represents k b.1.2 (tableRows n z G) ∧ Represents k b.2 (relate (shares F G) n z)
  reads u := u.2.2.2
  init := by
    intro k _ z
    exact ⟨⟨by simp,(Represents.zero k).congr (by simp [tableRows]),
      (Represents.zero k).congr (by simp [tableRows]),(Represents.zero k).congr
      (by simp [relate])⟩,Nat.zero_le _⟩
  step := by
    intro k n h t z b u v _ space e p
    have lt : n < k := by omega
    have x := f.addRow u v.2.1 lt p
    have y := g.addRow u v.2.2.1 lt p
    have legal : ∀ i < n+1, P k (entered z n e i) := by
      intro i hi
      unfold entered
      split
      · exact p
      exact v.1 _ (by omega)
    have cost := observe_price f g ((t,b),h,n,e)
    exact ⟨_,_,rfl,⟨legal,x,y,f.join u x y legal⟩,cost.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩

end GMP.Search.Mini

