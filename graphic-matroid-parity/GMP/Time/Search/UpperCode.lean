import GMP.Time.Search.LowerCode

/-!
# Forming an upper roll in one pass

Input names are in the required order. Each item reads its old
predecessor's slot. When there is a pivot, the final item is the
new tip, with level copied from the anchor rather than complemented.
-/

namespace GMP.Search.Roll.Upper

open GMP.Cost GMP.Graphic Names Ordered.Input Climb Climb.Blend

abbrev Params := ℕ × ℕ × ℕ × ℕ
abbrev Inputs := Params × Keys

namespace Params
abbrev day (a : Params) := a.1
abbrev g (a : Params) := a.2.1
abbrev tip (a : Params) := a.2.2.1
abbrev anchor (a : Params) := a.2.2.2
end Params

def make (v : Inputs × ℕ) : Run Item :=
  let a := v.1.1
  Cost.bind (readKey (v.1.2,v.2)) fun e =>
  Cost.bind (Cost.mul 2 a.day) fun b =>
  Cost.bind (Cost.add b 1) fun D =>
  Cost.bind (Cost.sub D e.1) fun h =>
  Cost.bind (Cost.eq v.2 a.g) fun skip =>
  Cost.bind (Cost.neg skip) fun live =>
  ret (v.2,h,live)

theorem make_checked : Expr Bit make := by certify_cost [readKey_checked]

def item (v : Inputs) (z : ℕ) : Item :=
  (z,2*v.1.day+1-(parentKey v.2 z).1,z != v.1.g)

theorem make_eq (v : Inputs) (z : ℕ) : make (v,z) = (item v z,14) := by
  by_cases e : z = v.1.g <;> simp [e,make,Cost.bind,readKey_eq,Cost.mul,Cost.add,Cost.sub,Cost.eq,Cost.neg,ret,item]

def take (w : ℕ × Inputs × Data) : Run (Inputs × Data) :=
  Cost.bind (make (w.2.1,w.1)) fun x =>
  Cost.frame Cost.appendCell (w.2.1,w.2.2,x)

theorem take_checked : Checked Bit take := by certify_cost [Lower.item_checked,make_checked]

def part := Each.run take 0

theorem part_checked : Checked Bit part := Each.checked .index take_checked _

def close (v : Inputs × Data) : Run (Inputs × Data) :=
  branch (Cost.eq v.1.1.tip 0) (fun _ => ret v)
    (fun _ => Cost.bind (Cost.read v.1.2.1 v.1.1.anchor (0,0)) fun h =>
      Cost.frame Cost.appendCell (v.1,v.2,v.1.1.tip,h.1,false))

theorem close_checked : Checked Bit close := by certify_cost [Lower.item_checked]

def create (w : Inputs × Array ℕ) : Run (Inputs × Data) :=
  Cost.bind (Cost.extend w 0 blank) fun u =>
  Cost.bind (part (u.1.2,u.1.1,u.2)) fun v =>
  close v.2

theorem create_checked : Checked Bit create := by certify_cost [part_checked,close_checked]

def extra (v : Inputs) : List Item :=
  if v.1.tip = 0 then [] else [(v.1.tip,(stamp v.2.1 v.1.anchor).1,false)]

theorem close_spec (v : Inputs) (d : Data) :
    (close (v,d)).1 = (v,(d.toList ++ extra v).toArray) ∧
    (close (v,d)).2 ≤ 8 := by
  by_cases h : v.1.tip = 0 <;>
    simp [close,branch,h,Cost.eq,ret,Cost.bind,Cost.read,Cost.frame,
      Cost.appendCell,extra,stamp]
  rw [← Array.toList_push,Array.toArray_toList]

theorem taken (l : List ℕ) (v : Inputs) (d : Data) :
    Each.applyAll take l (v,d) = ((v,(d.toList ++ l.map (item v)).toArray),20*l.length) := by
  induction l generalizing d with
  | nil => simp [Each.applyAll,ret]
  | cons z l ih =>
    simp only [Each.applyAll,take,Cost.bind,make_eq,Cost.frame,Cost.appendCell,ih,
      List.length_cons,Array.toList_push,List.append_assoc,List.singleton_append,List.map_cons,
      Prod.mk.injEq,true_and]
    omega

theorem create_spec (v : Inputs) (a : Array ℕ) :
    (create (v,a)).1 = (v,(a.toList.map (item v) ++ extra v).toArray) ∧
    (create (v,a)).2 ≤ 15 + 23*a.size := by
  have spec := close_spec v (a.toList.map (item v)).toArray
  rw [List.toList_toArray] at spec
  simp only [create,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,part,
    Each.run_eq,taken,List.nil_append,Array.length_toList]
  exact ⟨spec.1,by omega⟩

end GMP.Search.Roll.Upper
