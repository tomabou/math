import GMP.Time.Search.CutInstall
import GMP.Structures.Generate

/-!
# Complete reverse sweep over the cut book

The two choice arrays have length 2N. The loop performs a bounded
number of scalar operations per created wall, independently of its
current depth and of the number of zero-weight ancestors traversed.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI
open GMP.Reduction.ArrayCode

def visit (s : Stage) := Cost.loop s.1.2.2.count (fun i v => step (i,v)) s

theorem visit_checked : Checked Bit visit := by certify_cost [step_checked]

def sweep (s : Source) : Run Stage :=
  Cost.bind (Cost.mul 2 s.2.2.dim) fun len =>
  Cost.bind (Cost.extend (s,len) len ((0,0) : Jump)) fun a =>
  Cost.bind (Cost.extend a a.1.2 Row.blank) fun z =>
  visit (z.1.1.1,z.1.2,z.2)

theorem sweep_checked : Checked Bit sweep := by certify_cost [visit_checked]

variable {n m k i j a : ℕ} {x : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)} {u : Token (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo} {d : Table}

def Working (f : Family (Node n m)) (c : Config (Node n m))
    (t : State (Node n m) Bit) (k : ℕ) (p : Tags.Table) (q : Book)
    (i : ℕ) (s : Stage) :=
  s.1 = (k,p,q) ∧ Written s.2.1 f k (f.size-i) ∧ Drawn s.2.2 f c t k (f.size-i)

theorem Frame.work (h : Frame f c t k p q) (i : ℕ) (hi : i < f.size) (s : Stage)
    (old : Working f c t k p q i s) :
    Working f c t k p q (i+1) (Frozen.step (i,s)).1 ∧ (Frozen.step (i,s)).2 ≤ 28 := by
  rcases s with ⟨s,b,d⟩
  obtain ⟨rfl,w,v⟩ := old
  let j := f.size-(i+1)
  have e : f.size = j + (i+1) := by unfold j; omega
  have small : j < f.size := by omega
  have prev : f.size-i = j+1 := by omega
  rw [prev] at w v
  obtain ⟨done,cost⟩ := h.step small w e d
  rw [done]
  exact ⟨⟨rfl,w.advance (small.trans h.book.bound),v.advance h small⟩,cost⟩

theorem Frame.sweep (h : Frame f c t k p q) :
    let z := Frozen.sweep (k,p,q)
    z.1.1 = (k,p,q) ∧ Written z.1.2.1 f k 0 ∧ Drawn z.1.2.2 f c t k 0 ∧
      z.2 ≤ 7+42*Tree.capacity n m := by
  let N := Tree.capacity n m
  let init : Stage :=
    ((k,p,q),Array.replicate (2*N) (0,0),Array.replicate (2*N) Row.blank)
  have start : Working f c t k p q 0 init :=
    ⟨rfl,blank_jumps _ _,blank_rows _ _ _ _⟩
  obtain ⟨ok,time⟩ := loop_bound (body := fun i s => Frozen.step (i,s)) _ start h.work
  unfold Working at ok
  rw [Nat.sub_self] at ok
  simp only [Frozen.sweep,visit,Cost.mul,Cost.bind,Cost.extend,Cost.alloc,h.book.stores.dimension,
    h.book.stores.length]
  refine ⟨ok.1,ok.2.1,ok.2.2,?_⟩
  let z := Cost.loop f.size (fun i s => Frozen.step (i,s)) init
  change 1 + (1 + 3*(2*N) + (1 + 3*(2*N) + z.2 + 1) + 1) + 1 ≤ 7+42*N
  change z.2 ≤ _ at time
  have := h.book.bound
  change f.size < N at this
  omega

end GMP.Search.Frozen
