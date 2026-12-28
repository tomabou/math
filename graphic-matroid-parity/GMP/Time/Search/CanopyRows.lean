import GMP.Time.Search.CanopyClose

/-!
# Preparing the five child records of a split
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

abbrev Shape := ℕ × ℕ
abbrev Shapes := Shape × (Shape × Shape) × Shape × Shape
abbrev Plan := Shapes × ℕ × ℕ × ℕ
abbrev Keys := ℕ × ℕ × Plan

def part (y : Shapes) (j : ℕ) :=
  if j = 0 then y.1 else if j = 1 then y.2.1.1 else if j = 2 then y.2.1.2
  else if j = 3 then y.2.2.1 else y.2.2.2

def address (v : Plan) (j : ℕ) := v.2.2.1 + j*v.2.2.2

def nextRow (c : Keys) (j : ℕ) : Row :=
  (part c.2.2.1 j,(c.1,c.2.1),(c.2.2.2.1,address c.2.2 j),0)

def pick (z : Shapes × ℕ) : Run Shape :=
  branch (Cost.eq z.2 0) (fun _ => ret z.1.1) fun _ =>
  branch (Cost.eq z.2 1) (fun _ => ret z.1.2.1.1) fun _ =>
  branch (Cost.eq z.2 2) (fun _ => ret z.1.2.1.2) fun _ =>
  branch (Cost.eq z.2 3) (fun _ => ret z.1.2.2.1) (fun _ => ret z.1.2.2.2)

def make (z : Keys × ℕ) : Run Row :=
  let c := z.1
  let v := c.2.2
  Cost.bind (pick (v.1,z.2)) fun r =>
  Cost.bind (Cost.mul z.2 v.2.2.2) fun x =>
  Cost.bind (Cost.add v.2.2.1 x) fun y =>
  ret (r,(c.1,c.2.1),(v.2.1,y),0)

theorem pick_expr : Expr Bit pick := by certify_cost
theorem make_expr : Expr Bit make := by certify_cost [pick_expr]

theorem pick_spec (y : Shapes) (j : ℕ) :
    ∃ d, pick (y,j) = (part y j,d) ∧ d ≤ 8 := by
  unfold pick part branch Cost.eq ret
  simp only [decide_eq_true_eq]
  split_ifs <;> exact ⟨_,rfl,by simp⟩

theorem make_spec (c : Keys) (j : ℕ) :
    ∃ d, make (c,j) = (nextRow c j,d) ∧ d ≤ 13 := by
  obtain ⟨d,e,w⟩ := pick_spec c.2.2.1 j
  refine ⟨d+(1+(1+0+1)+1)+1,?_,by omega⟩
  simp only [make,Cost.bind,e,Cost.mul,Cost.add,ret,nextRow,address]

end GMP.Search.Canopy

