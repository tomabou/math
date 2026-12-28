import GMP.Time.Search.WireConnect
import GMP.Time.Search.VEBRange

/-!
# Recording all nonempty interval starts and locating current owners
-/

namespace GMP.Search.Atlas.Fast

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Parcel

abbrev Insert := (Store × ℕ × Group) × VEB.Index

def bounds (z : (Store × ℕ × Group) × ℕ) : Run (ℕ × ℕ × ℕ) :=
  Cost.bind (Cost.div z.2 2) fun k =>
  Cost.bind (Cost.mod z.2 2) fun d =>
  Cost.bind (Canopy.pick (z.1.2.2,k)) fun r =>
  Cost.bind (readBounds (z.1.1,r)) fun p =>
  Cost.bind (Cost.add z.1.2.1 k) fun i =>
  Cost.branch (Cost.eq d 0) (fun _ => ret (i,p.1)) (fun _ => ret (i,p.2))

def patch (z : ℕ × Insert) : Run Insert :=
  Cost.bind (bounds (z.2.1,z.1)) fun u =>
  Cost.branch (Cost.lt u.2.1 u.2.2)
    (fun _ => Cost.frame VEB.put (z.2.1,z.2.2,u.2.1,u.1)) (fun _ => ret z.2)

def install (x : Insert) : Run Insert := Cost.loop 10 (fun i y => patch (i,y)) x

def owner (x : VEB.Index × ℕ) :=
  Cost.bind (VEB.get x) fun r => ret (r.1,r.2.2)

def owners := fourPass owner

theorem bounds_expr : Expr Bit bounds := by
  certify_cost [Canopy.pick_expr,readBounds_expr]

theorem patch_checked : Checked Bit patch := by
  certify_cost [bounds_expr,VEB.put_checked]

theorem install_checked : Checked Bit install := by certify_cost [patch_checked]
theorem owner_checked : Checked Bit owner := by certify_cost [VEB.get_checked]
theorem owners_checked : Checked Bit owners := fourPass_checked owner_checked

variable {n t d : ℕ} {f : Directory} {v : Group} {b : VEB.Index}

theorem read_bounds (s : Store) (n : ℕ) (v : Group) (t : ℕ) :
    ∃ d, bounds ((s,n,v),t) = ((n+t/2,interval s (part v (t/2)) (t%2)),d) ∧
      d ≤ 24 := by
  obtain ⟨d,u,w⟩ := Canopy.pick_spec v (t/2)
  refine ⟨1+(1+(d+(6+(1+2+1)+1)+1)+1)+1,?_,by omega⟩
  dsimp only [bounds]
  simp only [Cost.bind,Cost.div,Cost.mod,u,bounds_eq,Cost.add]
  simp only [Cost.branch,Cost.eq,decide_eq_true_eq,ret,interval]
  split_ifs <;> rfl

end GMP.Search.Atlas.Fast

