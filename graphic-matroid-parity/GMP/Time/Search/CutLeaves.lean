import GMP.Time.Search.CutSweep

/-!
# Materializing the smallest positive cut of each raw position

The raw and creation addresses remain disjoint. The other four
fields name the positive cut, if any, sharing that numeric address.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI
open GMP.Structures.Generation

def leaf (z : Stage × ℕ) : Run (Stage × Row) :=
  Cost.bind (Cost.read z.1.2.2 z.2 Row.blank) fun d =>
  Cost.bind (Cost.read z.1.1.2.2.links z.2 0) fun i =>
  Cost.bind (Cost.read z.1.2.1 i (0,0)) fun j =>
  branch (Cost.eq z.2 0) (fun _ => ret (z.1,0,d.2)) (fun _ => ret (z.1,j.1,d.2))

theorem leaf_checked : Checked Bit leaf := by certify_cost

def newRow (s : Stage) (i : ℕ) : Row :=
  (if i = 0 then 0 else (memo s.2.1 (s.1.2.2.link i)).1,(getRow s.2.2 i).2)

theorem leaf_eq (s : Stage) (i : ℕ) :
    leaf (s,i) = ((s,newRow s i),8) := by
  by_cases h : i = 0 <;>
    simp [leaf,newRow,getRow,Cost.bind,Cost.read,Cost.eq,branch,ret,h,Book.link,Union.elt,memo]

def leaves (s : Stage) : Run (Stage × Table) :=
  Cost.bind (Cost.mul 2 s.1.2.2.dim) fun N =>
  fill leaf Row.blank (N,s)

theorem leaves_checked : Checked Bit leaves := by
  certify_cost [fill_checked (F := Bit) (by certify_cost) leaf_checked Row.blank]

variable {n m k i j a : ℕ} {x : Node n m} {t : UMP.HI.State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)} {u : Token (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo} {d : Table}

structure Recorded (d : Table) (f : Family (Node n m)) (c : Config (Node n m))
    (t : UMP.HI.State (Node n m) Bit) (k : ℕ) : Prop where
  size : d.size = 2*Tree.capacity n m
  zero : (getRow d 0).smallest = 0
  raw : ∀ x, (getRow d (num x)).smallest = (f.cursor k (.raw x)).1
  active : ∀ j, f.keep k j → (getRow d (f.cid k j)).2 = (cutRow f c t k j).2
  other : ∀ r < 2*Tree.capacity n m, (∀ j, f.keep k j → r ≠ f.cid k j) →
    (getRow d r).2 = Row.blank.2

theorem Frame.leaves (h : Frame f c t k p q) (w : Written b f k 0)
    (v : Drawn d f c t k 0) :
    let s : Stage := ((k,p,q),b,d)
    let z := Frozen.leaves s
    z.1.1 = s ∧ Recorded z.1.2 f c t k ∧ z.2 ≤ 5+30*Tree.capacity n m := by
  let s : Stage := ((k,p,q),b,d)
  let N := Tree.capacity n m
  have calls : Calls leaf s (2*N) (newRow s) 8 := by
    intro i _
    rw [leaf_eq]
    exact ⟨rfl,le_rfl⟩
  obtain ⟨e,⟨sz,all⟩,price⟩ := calls.spec Row.blank
  let out := (fill leaf Row.blank (2*N,s)).1.2
  have lookup (i) (hi : i < 2*N) : getRow out i = newRow s i := by
    unfold getRow out
    rw [all i hi]
    rfl
  have nz : 0 < N := N_pos _ _
  have ok : Recorded out f c t k := by
    refine ⟨sz,?_,?_,?_,?_⟩
    · rw [lookup _ (by omega),newRow,ite_eq_left rfl]
    · intro x
      have lt : num x < N := bound x
      rw [lookup _ (by omega),newRow,ite_eq_right (positive x).ne']
      exact congrArg Prod.fst (w.at_parent (u := .raw x) h True.intro (fun _ _ => Nat.zero_le _))
    · intro j keep
      rw [lookup _ (Family.cid_bound h.book.bound keep.1),newRow]
      simpa only [s] using congrArg Prod.snd (v.active j keep (Nat.zero_le _))
    intro i lt no
    rw [lookup _ lt,newRow]
    simpa only [s] using congrArg Prod.snd (v.other i (fun _ t _ => no _ t))
  simp only [Frozen.leaves,Cost.bind,Cost.mul,h.book.stores.dimension]
  refine ⟨e,ok,?_⟩
  change 1 + (fill leaf Row.blank (2*N,s)).2 + 1 ≤ 5+30*N
  omega

end GMP.Search.Frozen
