import GMP.Time.Search.WireLong

/-!
# Selecting an existing jump or skipping its unused address
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

def cast (x : Request × Mark) : Run Lane :=
  Cost.bind (read (x.1.1.1.2,x.1.2,x.2.1)) fun y =>
  Cost.branch (Cost.eq y.1 0) (fun _ => cleared 0) fun _ =>
  Cost.branch (Cost.eq x.2.1 0) (fun _ => side (x,y)) (fun _ => upper (x,y))

theorem cast_expr : Expr Bit cast := by
  unfold cast
  certify_cost [read_expr,cleared_expr,side_expr,upper_expr]

def poles : Sheet Request Mask :=
  ⟨rowIndex.product (.product (.fixed 1024 (by decide)) (.fixed 5 (by decide))),cast,cast_expr⟩

inductive Spans (a : Site) (i : ℕ) : Relation where
  | one {j : ℕ} {y : Pattern} {t : ℕ} :
      a.room i 0 → a.row y → t < 1024 → Off a.tree i 0 j →
      Spans a i (.gate a.site j true y (a.pick i j t)) (.span a.site i 0 y t)
  | low {d : ℕ} {y : Pattern} {t : ℕ} :
      a.room i (d+1) → a.row y → t < 1024 →
      Spans a i (.span a.site i d y (a.cut i i d t)) (.span a.site i (d+1) y t)
  | high {d : ℕ} {y : Pattern} {t : ℕ} :
      a.room i (d+1) → a.row y → t < 1024 →
      Spans a i (.span a.site (a.tree.path i d) d y (a.cut i (a.tree.path i d) d t))
        (.span a.site i (d+1) y t)

def pulse (a : Site) (i j : ℕ) (y : Pattern) (t : ℕ) : ℕ → Lane
  | 0 => siteSide a i j y t
  | d+1 => siteUpper a i j d y t

theorem cast_blank (g : Given a N K H i m) (h : d < a.height) (x : ¬a.room i d)
    (y : Pattern) (t j : ℕ) :
    cast (request a m i,d,y,t,j) = (skip,13) := by
  have u : a.tree.path i d = 0 := by_contra fun v => x ((g.room h).mpr v)
  simp only [cast,request,Cost.bind,g.read h,info,u,Cost.branch,Cost.eq,decide_true,
    ite_true,cleared_eq]

theorem cast_spec (g : Given a N K H i m) (q : a.room i d)
    (u : j < 5) (y : Pattern) (t : ℕ) :
    (cast (request a m i,d,y,t,j)).1 = pulse a i j y t d ∧
      (cast (request a m i,d,y,t,j)).2 ≤ 16431 := by
  have x := (g.room q.1).mp q
  unfold cast
  dsimp only [request]
  simp only [g.read q.1,Cost.bind,Cost.branch,Cost.eq]
  have z : (info a i d).1 ≠ 0 := x
  simp only [z,decide_false,Bool.false_eq_true,ite_false]
  cases d with
  | zero =>
    simp only [decide_true,ite_true]
    obtain ⟨b,v⟩ := side_spec g q u y t
    unfold label request at v
    exact ⟨b,by omega⟩
  | succ d =>
    simp only [Nat.succ_ne_zero,decide_false,Bool.false_eq_true,ite_false]
    obtain ⟨b,v⟩ := upper_spec g q j y t
    unfold label request at v
    exact ⟨b,by omega⟩

end GMP.Search.Wire.Print

