import GMP.Time.Search.Arrange
import GMP.Time.Search.Singles

/-!
# The complete paid union operation

The calling code supplies an arbitrary vertex in the first class,
not its physical representative. After a union that representative
may already be an empty slot.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic

def stitch (z : (ℕ × ℕ) × Data) : Run Data :=
  Cost.bind (Cost.read z.2.reps z.1.1 0) fun i =>
  Cost.bind (Cost.read z.2.reps z.1.2 0) fun j =>
  Cost.bind (Cost.read z.2.names i 0) fun k =>
  branch (Cost.eq i j)
    (fun _ => ret z.2)
    (fun _ => arrange ((i,j,k),z.2))

theorem stitch_checked : Checked Bit stitch := by certify_cost [arrange_checked]

variable {d : Data} {N x y : ℕ}

structure Linked (d : Data) (N x y : ℕ) (u : Run Data) : Prop where
  valid : Valid u.1 N
  root : ∀ z < N, u.1.root z = if d.root z = d.root y then d.root x else d.root z
  cost : u.2 + potential u.1 N ≤ 50 + potential d N

theorem stitch_eq (d : Data) (x y : ℕ) :
    stitch ((x,y),d) =
      if d.rep x = d.rep y then (d,8)
      else let v := arrange ((d.rep x,d.rep y,d.root x),d)
           (v.1,v.2+8) := by
  by_cases e : d.rep x = d.rep y
  · rw [ite_eq_left e]
    unfold Data.rep elt at e
    simp [stitch,Cost.read,Cost.bind,branch,Cost.eq,e,ret]
  rw [ite_eq_right e]
  unfold Data.rep elt at e
  simp [stitch,Cost.read,Cost.bind,branch,Cost.eq,e,Data.root,Data.rep,Data.tag,elt]
  omega

theorem stitch_spec (v : Valid d N) (hx : x < N) (hy : y < N) :
    Linked d N x y (stitch ((x,y),d)) := by
  rw [stitch_eq]
  split
  · next e =>
    have same := (v.same hx hy).mpr e
    refine ⟨v,?_,by dsimp only; omega⟩
    intro z hz
    dsimp only
    split
    · next h => exact h.trans same.symm
    rfl
  · next ne =>
    have q := arranged v (v.bound _ hx) (v.bound _ hy) ne (v.canon _ hx).1 (v.canon _ hx).2
    refine ⟨q.valid,?_,by have := q.cost; dsimp only; omega⟩
    intro z hz
    dsimp only
    rw [q.name _ hz]
    simp only [← v.same hz hx,← v.same hz hy]
    split_ifs <;> grind only

end GMP.Search.Union
