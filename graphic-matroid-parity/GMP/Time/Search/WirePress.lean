import GMP.Time.Search.WireBundle

/-!
# Serial emission of charged scalar arc descriptions
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
variable {E T : Type} {n b c : ℕ} {R : Relation}

structure Press (E : Type) where
  emit : E × ℕ → Run Lane
  expr : Expr Bit emit

namespace Press

abbrev State (E : Type) := (E × ℕ) × Batch

variable (w : Press E)

def tick (x : ℕ × State E) : Run (State E) :=
  Cost.bind (w.emit (x.2.1.1,x.1)) fun e =>
  Cost.frame publish (x.2.1,e,x.2.2)

def sweep (x : State E) : Run (E × Batch) :=
  Cost.bind (Cost.loop x.1.2 (fun i z => w.tick (i,z)) x) fun y => ret (y.1.1,y.2)

theorem tick_checked : Checked Bit w.tick := by
  unfold tick
  certify_cost [w.expr,publish_checked]

theorem sweep_checked : Checked Bit w.sweep := by
  unfold sweep
  certify_cost [w.tick_checked]

def lists (e : E) (n : ℕ) := (List.range n).map fun i => (w.emit (e,i)).1

theorem loop_eq (e : E) (x : Batch) (n j : ℕ) (h : j ≤ n)
    (q : ∀ i < n, (w.emit (e,i)).2 ≤ c) :
    ∃ y d, Cost.loop j (fun i t => w.tick (i,t)) ((e,n),x) = (((e,n),y),d) ∧
      y.toList = x.toList ++ w.lists e j ∧ d ≤ 1+j*(c+7) := by
  induction j with
  | zero => exact ⟨x,1,rfl,by simp [lists],by simp⟩
  | succ j ih =>
    obtain ⟨y,d,g,t,k⟩ := ih (Nat.le_of_succ_le h)
    refine ⟨y.push (w.emit (e,j)).1,d+((w.emit (e,j)).2+4+1)+2,?_,?_,?_⟩
    · rw [Cost.loop_succ,g]
      simp only [tick,Cost.bind,Cost.frame,publish_eq]
    · simp [t,lists,List.range_succ]
    rw [Nat.succ_mul]
    have := q _ h
    omega

theorem spec (e : E) (x : Batch) (n : ℕ) (q : ∀ i < n, (w.emit (e,i)).2 ≤ c)
    (a : Bundle (w.lists e n) R) :
    ∃ y d, w.sweep ((e,n),x) = ((e,y),d) ∧ Added x y R ∧ d ≤ 2+n*(c+7) := by
  obtain ⟨y,d,g,t,k⟩ := w.loop_eq e x n n le_rfl q
  refine ⟨y,d+0+1,?_,⟨_,t,a⟩,by omega⟩
  simp only [sweep,Cost.bind,g,ret]

end Press

end GMP.Search.Wire.Print

