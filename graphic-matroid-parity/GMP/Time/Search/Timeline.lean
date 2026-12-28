import GMP.Time.Search.Clock
import GMP.Time.Search.Records

/-!
# An indexed realization of the active lists

A level is an append-only vector. Every append writes the reverse
position of that vertex at the same time. Both directions of lookup
use constant-time scalar expressions.
-/

namespace GMP.Search.Timeline

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Climb.Blend

abbrev Table := Stamps × Arena.Store

def allocate (N : ℕ) : Run Table :=
  Cost.bind (Cost.extend N N ((0,0) : Clock)) fun w =>
  Cost.frame Arena.empty (w.2,w.1)

theorem allocate_checked : Checked Bit allocate := by certify_cost [Arena.empty_checked]

theorem allocate_eq (N : ℕ) :
    allocate N = ((Array.replicate N (0,0),(Arena.empty N).1),5+6*N) := by
  simp only [allocate,Cost.bind,Cost.frame,Cost.extend,Cost.alloc,Arena.empty_eq,
    Prod.mk.injEq,true_and]
  omega

def write (z : Table × ℕ × ℕ) : Run Table :=
  Cost.bind (Arena.sizeAt (z.1.2,z.2.1)) fun i =>
  Cost.bind (Cost.edit ((z.1.2,z.2.1,z.2.2),z.1.1) z.2.2 (z.2.1,i)) fun r =>
  Cost.frame Arena.add (r.2,r.1)

theorem write_checked : Checked Bit write := by
  certify_cost [Arena.size_checked,Arena.add_checked]

def set (z : Table) (p x : ℕ) : Table :=
  (z.1.setIfInBounds x (p,Arena.count z.2 p),Arena.put z.2 p x)

theorem write_val (z : Table) (p x : ℕ) : (write (z,p,x)).1 = set z p x := by
  simp only [write,Cost.bind,Cost.frame,Cost.edit,Cost.write,Arena.size_eq,Arena.add_spec,set]

theorem write_time (z : Table) (p x : ℕ) :
    (write (z,p,x)).2 = (Arena.add (z.2,p,x)).2 + 5 := by
  simp only [write,Cost.bind,Cost.frame,Cost.edit,Cost.write,Arena.size_eq]
  omega

def amount (z : Table) := Arena.potential z.2

variable {n m i j p r : ℕ} {s : UMP.HI.State (Node n m) Bit} {c : Config (Node n m)}
  {v : VL (Node n m)} {x y : Node n m} {z : Table}

def lists (v : VL (Node n m)) (p : ℕ) := (v.bucket p).map num

structure Stores (z : Table) (v : VL (Node n m)) : Prop where
  size : z.1.size = Tree.capacity n m
  bins : Arena.Holds z.2 (Tree.capacity n m) (lists v)
  loc : Located z.1 v

theorem stores_empty (n m : ℕ) : Stores (n := n) (m := m) (allocate (Tree.capacity n m)).1
    (VL.init []) := by
  rw [allocate_eq]
  refine ⟨Array.size_replicate,?_,?_⟩
  · have e : lists (n := n) (m := m) (VL.init []) = fun _ => [] := by
      funext p; simp [lists,VL.init]
    rw [e]
    exact Arena.holds_empty _
  intro p i x h
  simp [VL.read,VL.init] at h

theorem Stores.len (a : Stores z v) (p : ℕ) : Arena.count z.2 p = v.size p := by
  rw [a.bins.count_eq,lists,List.length_map]
  rfl

theorem Stores.read (a : Stores z v) (h : v.read p i = some x) :
    Arena.record z.2 p i = num x := by
  have hit := a.bins.entry p i (by rw [lists,List.length_map]; exact VL.bound h)
  rw [lists,List.getElem?_map,show (v.bucket p)[i]? = _ from h] at hit
  exact (Option.some.inj hit).symm

theorem Stores.cost (a : Stores z v) (small : p < Tree.capacity n m) (x : ℕ) :
    (write (z,p,x)).2 + amount (set z p x) ≤ 76 + amount z := by
  have paid := a.bins.safe.charge (a.bins.size.symm ▸ small : p < z.2.1.size) x
  rw [write_time,amount,set,amount]
  dsimp only
  omega

theorem Stores.one (a : Stores z v) (small : p < Tree.capacity n m)
    (fresh : ∀ r, x ∉ v.bucket r) :
    Stores (set z p (num x)) (v.push [x] fun _ => p) := by
  refine ⟨(Array.size_setIfInBounds ..).trans a.size,a.bins.append small _ ?_,?_⟩
  · intro j
    by_cases e : j = p
    · subst j; simp [lists,VL.push]
    · simp [lists,VL.push,e,Ne.symm e]
  intro q j y hit
  rcases VL.origin hit with old|⟨after,mem,lev⟩
  · have neq : num x ≠ num y := fun e => fresh q (Names.injective e ▸ VL.member old)
    simp [set,stamp,neq,show z.1[num y]?.getD (0,0) = _ from a.loc old]
  obtain rfl := List.mem_singleton.mp mem
  subst q
  have j0 : j = v.size p := by
    have max := VL.bound hit
    simp [VL.size,VL.push] at max
    unfold VL.size at after ⊢
    omega
  have inside : num y < z.1.size := a.size.symm ▸ bound y
  simp [set,stamp,inside,a.len,j0]

end GMP.Search.Timeline
