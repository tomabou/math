import GMP.Queries.Pool.Prefix

/-!
# Direct access and dense iteration over the same collection

A lookup by slot reads its inverse place and tests it against the
current length. An iteration step on a dense place reads one forward
link and the corresponding record. No interval scan visits an unused
slot. Both operations see mutations of the same table.
-/

namespace GMP.Queries.Pool

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index

abbrev Data (A : Type) := Table × Array A

variable {A : Type} {M : ℕ} {s t : Multiset (Row A)} {x : Row A}
  {v : Data A} {z : Array A}

def newValues (b : A) (M : ℕ) : Run (Array A) := alloc M b

def init (b : A) (M : ℕ) : Run (Data A) :=
  Cost.bind (Rings.start M) fun u =>
  Cost.bind (newValues b M) fun a =>
  ret ((0,u),a)

def change : Handler (Row A) (Data A) :=
  fun z =>
  Cost.bind (frame route ((z.1.2,z.2.2),(z.2.1,z.2.2.1),z.1.1)) fun a =>
  Cost.edit (a.2,a.1.1) a.1.2.1 a.1.2.2

def fetch (b : A) (z : Data A × ℕ) : Run (Maybe A) :=
  Cost.bind (Cost.read z.1.1.2.2 z.2 0) fun i =>
  Cost.bind (Cost.lt i z.1.1.1) fun ok =>
  Cost.bind (Cost.read z.1.2 z.2 b) fun y =>
  ret (ok,y)

def atPos (b : A) (z : Data A × ℕ) : Run (Row A) :=
  Cost.bind (Cost.read z.1.1.2.1 z.2 0) fun i =>
  Cost.bind (Cost.read z.1.2 i b) fun y =>
  ret (i,y)

theorem init_checked (u : Scalar Keys.Bit A) (b : A) :
    Checked Keys.Bit (init b) := by certify_cost [Rings.start_checked (F := Keys.Bit)]

theorem change_checked (u : Scalar Keys.Bit A) : Checked Keys.Bit (change (A := A)) := by
  certify_cost [route_checked]

theorem fetch_checked (u : Scalar Keys.Bit A) (b : A) : Expr Keys.Bit (fetch b) := by
  certify_cost

theorem at_checked (u : Scalar Keys.Bit A) (b : A) : Expr Keys.Bit (atPos b) := by
  certify_cost

def Contains (s : Multiset (Row A)) (z : Array A) :=
  ∀ x ∈ s, z[x.1]? = some x.2

structure Valid (M : ℕ) (v : Data A) (s : Multiset (Row A)) : Prop where
  size : v.2.size = M
  slots : Layout M v.1 s
  data : Contains s v.2

theorem init_spec (M : ℕ) (b : A) :
    Valid M (init b M).1 0 ∧ (init b M).2 = 8+14*M := by
  exact ⟨⟨Array.size_replicate,initial _,by simp [Contains]⟩,by
    simp only [init,Cost.bind,newValues,alloc,ret,Rings.start_cost]
    omega⟩

theorem Contains.update (a : Contains s z) (l : Legal M (x ::ₘ s)) (size : z.size = M) :
    Contains (x ::ₘ s) (z.setIfInBounds x.1 x.2) := by
  have q := split l
  have sm : x.1 < z.size := size.symm ▸ q.1
  intro y hy
  rcases Multiset.mem_cons.mp hy with eq|inS
  · subst y; simp [sm]
  · have ne : x.1 ≠ y.1 := fun e => q.2.1 (Multiset.mem_map.mpr ⟨y,inS,e.symm⟩)
    simp [ne,a _ inS]

theorem Contains.tail (a : Contains (x ::ₘ s) z) : Contains s z :=
  fun y hy => a y (Multiset.mem_cons_of_mem hy)

theorem change_spec (M : ℕ) :
    Supports (change (A := A)) (Legal M) (Valid M) 21 := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro v s t ⟨b,x⟩ a l r e
  have k : (change (v,b,x)).2 = 21 := by
    simp only [change,Cost.bind,Cost.edit,Cost.write,frame,route_cost]
  refine ⟨?_,k.le⟩
  change Valid M ((route ((b,x.1),v.1)).1,v.2.setIfInBounds x.1 x.2) t
  have len : (v.2.setIfInBounds x.1 x.2).size = M := by simp [a.size]
  cases b
  · change s = x ::ₘ t at e
    subst s
    exact ⟨len,a.slots.erase l,((a.data.tail).update l a.size).tail⟩
  · change t = x ::ₘ s at e
    subst t
    exact ⟨len,a.slots.insert (x := x) r,a.data.update r a.size⟩

end GMP.Queries.Pool
