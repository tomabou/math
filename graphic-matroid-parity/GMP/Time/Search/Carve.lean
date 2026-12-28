import GMP.Time.Search.FanOut

/-!
# Scalar code for the five output slots

The input consists of the region and the two selected ranks.
There are two common-ancestor queries and no ascent to a root.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Near (port middle)
open GMP.Search.Geometry GMP.Cost GMP.Queries.Digit

def pivotRead (x : Store × ℕ × ℕ) :=
  Cost.bind (leafNode x.1 x.2.1) fun a =>
  Cost.bind (leafNode x.1 x.2.2) fun b =>
  lca x.1 a b

def projectRead (x : Store × ℕ × ℕ) :=
  branch (Cost.eq x.2.2 0) (fun _ => ret x.2.1)
    fun _ => lca x.1 x.2.1 x.2.2

def chooseRead (x : Store × ℕ × ℕ) :=
  Cost.bind (treeNode x.1 x.2.1) fun a =>
  Cost.bind (treeNode x.1 a.right) fun r =>
  Cost.le r.first x.2.2

def insideRead (x : Store × ℕ × ℕ) : Run Duo :=
  let v := x.2.2
  Cost.bind (treeNode x.1 x.2.1) fun a =>
  Cost.bind (treeNode x.1 v) fun b =>
  Cost.bind (chooseRead (x.1,x.2.1,b.first)) fun k =>
  branch (ret k)
    (fun _ => ret ((a.left,0),a.right,v))
    (fun _ => ret ((a.left,v),a.right,0))

def halvesRead (x : (Store × ℕ) × ℕ × ℕ) : Run Duo :=
  branch (Cost.lt x.1.2 x.2.1)
    (fun _ => insideRead (x.1.1,x.2))
    (fun _ => ret ((x.2.1,0),x.2.1,x.2.1))

def ribsRead (x : (Store × ℕ) × ℕ × ℕ × ℕ) : Run (Duo × ℕ) :=
  let w := x.1.2
  let z := x.2.1
  let v := x.2.2.1
  branch (Cost.eq w z) (fun _ => ret (((w,w),w,w),v)) fun _ =>
  Cost.bind (treeNode x.1.1 w) fun a =>
  Cost.bind (chooseRead (x.1.1,w,x.2.2.2)) fun k =>
  branch (ret k)
    (fun _ => ret (((a.right,z),a.left,v),0))
    (fun _ => ret (((a.left,z),a.right,v),0))

abbrev Input := (Store × ℕ) × Shape × ℕ × ℕ

def carve (x : Input) : Run Group :=
  Cost.bind (pivotRead (x.1.1,x.2.2)) fun z =>
  Cost.bind (projectRead (x.1.1,z,x.2.1.2)) fun w =>
  Cost.bind (ribsRead ((x.1.1,w),z,x.2.1.2,x.2.2.1)) fun r =>
  Cost.bind (halvesRead (x.1,z,r.2)) fun h =>
  ret ((x.2.1.1,w),r.1,h)

theorem pivotRead_expr : Expr Bit pivotRead := by certify_cost
theorem projectRead_expr : Expr Bit projectRead := by certify_cost
theorem chooseRead_expr : Expr Bit chooseRead := by
  unfold chooseRead Node.right Node.first
  certify_cost

theorem insideRead_expr : Expr Bit insideRead := by
  unfold insideRead Node.right Node.left Node.first
  certify_cost [chooseRead_expr]

theorem halvesRead_expr : Expr Bit halvesRead := by certify_cost [insideRead_expr]

theorem ribsRead_expr : Expr Bit ribsRead := by
  unfold ribsRead Node.right Node.left
  certify_cost [chooseRead_expr]

theorem carve_expr : Expr Bit carve := by
  unfold carve
  certify_cost [pivotRead_expr,projectRead_expr,ribsRead_expr,halvesRead_expr]

theorem pivotRead_eq (s : Store) (e f : ℕ) :
    pivotRead (s,e,f) = (GMP.Near.pivot s e f,29) := by
  simp only [pivotRead,Cost.bind,lca_cost,GMP.Near.pivot]
  rfl

theorem projectRead_spec (s : Store) (z v : ℕ) :
    (projectRead (s,z,v)).1 = shoulder s z v ∧ (projectRead (s,z,v)).2 ≤ 27 := by
  by_cases overlap : v = 0 <;>
    simp [projectRead,branch,Cost.eq,ret,lca_cost,overlap,shoulder]

theorem chooseRead_eq (s : Store) (u e : ℕ) : chooseRead (s,u,e) = (choose s u e,5) := rfl

theorem insideRead_eq (s : Store) (u v : ℕ) :
    insideRead (s,u,v) = ((clip s u v false,clip s u v true),11) := by
  simp only [insideRead,Cost.bind,chooseRead_eq,branch,ret,clip,port,← show ∀ u, node s u = (treeNode s u).1 from
    fun _ => rfl]
  cases choose s u (node s v).first <;> rfl

theorem halvesRead_spec (s : Store) (N z v : ℕ) :
    let q := halvesRead ((s,N),z,v)
    q.1 = split s N z v ∧ q.2 ≤ 13 := by
  by_cases big : N < z <;> simp [halvesRead,Cost.lt,branch,ret,big,split,insideRead_eq]

theorem ribsRead_spec (s : Store) (w z v e : ℕ) :
    let q := ribsRead ((s,w),z,v,e)
    q.1 = (ribs s w z v e,residual w z v) ∧ q.2 ≤ 11 := by
  by_cases eq : w = z
  · simp [ribsRead,Cost.eq,branch,ret,eq,ribs,residual]
  simp only [ribsRead,Cost.eq,branch,Cost.bind,ret,chooseRead_eq,ribs,residual,along,across,port,
    decide_eq_true_eq,eq,ite_false,node]
  by_cases side : choose s w e = true
  · simp [side,treeNode,Cost.read]
  simp [Bool.eq_false_iff.mpr side,treeNode,Cost.read]

theorem carve_spec (s : Store) (N : ℕ) (p : Shape) (e f : ℕ) :
    let q := carve ((s,N),p,e,f)
    q.1 = group s N p e f ∧ q.2 ≤ 84 := by
  let z := GMP.Near.pivot s e f
  let w := shoulder s z p.2
  obtain ⟨a,aa⟩ := projectRead_spec s z p.2
  obtain ⟨b,bb⟩ := ribsRead_spec s w z p.2 e
  obtain ⟨c,cc⟩ := halvesRead_spec s N z (residual w z p.2)
  dsimp only [w,z] at *
  simp only [carve,Cost.bind,ret,pivotRead_eq,a,b,c,group]
  exact ⟨trivial,by omega⟩

end GMP.Search.Parcel

