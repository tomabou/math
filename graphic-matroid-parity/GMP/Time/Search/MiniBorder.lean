import GMP.Time.Search.MiniMeasure

/-!
# Adding a border to a strict comparison matrix
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Border := Kit × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def corner (z : Kit × ℕ × ℕ × ℕ) : Run ℕ :=
  Cost.bind (unit (z.1,z.2.1,z.2.1)) fun c =>
  branch (Cost.lt z.2.2.1 z.2.2.2) (fun _ => ret c) (fun _ => ret 0)

def stitch (z : Border) : Run ℕ :=
  let t := z.1
  let u := z.2.1
  let l := z.2.2.1
  let r := z.2.2.2.1
  let n := z.2.2.2.2.1
  Cost.bind (corner (t,z.2.2.2.2)) fun w =>
  Cost.bind (before (t,n,n)) fun old =>
  Cost.bind (exclude (t,old,r)) fun a =>
  Cost.bind (reverse (t,a)) fun b =>
  Cost.bind (either (t,w,b)) fun c =>
  Cost.bind (either (t,u,l)) fun d =>
  either (t,d,c)

theorem corner_expr : Expr Bit corner := by certify_cost [unit_expr]
theorem stitch_expr : Expr Bit stitch := by
  certify_cost [corner_expr,before_expr,exclude_expr,reverse_expr,either_expr]

theorem corner_cost (z : Kit × ℕ × ℕ × ℕ) : (corner z).2 = 9 := by
  by_cases h : z.2.2.1 < z.2.2.2 <;> simp [corner,Cost.bind,unit_cost,branch,Cost.lt,ret,h]

theorem stitch_cost (z : Border) : (stitch z).2 = 65 := by
  simp only [stitch,Cost.bind,corner_cost,before_cost,exclude_cost,reverse_cost,either_cost]

variable {k n a l r : ℕ} {v w : Values} {t : Kit}

theorem Kit.Valid.corner (g : Kit.Valid k t) (hn : n < k) (x y : ℕ) :
    Represents k (Mini.corner (t,n,x,y)).1 (fun i j => i=n ∧ j=n ∧ x<y) := by
  by_cases test : x < y
  · simp only [Mini.corner,Cost.bind,branch,Cost.lt,test,decide_true,ite_true,ret]
    exact (g.unit hn hn).congr (by simp [dot])
  simp only [Mini.corner,Cost.bind,branch,Cost.lt,test,decide_false,Bool.false_eq_true,ite_false,ret]
  exact (Represents.zero k).congr (by simp)

theorem stitch_formula (v w : Values) (n x y i j : ℕ) :
    orR (orR (compareR n v w) (limits n v y n))
      (orR (fun i j => i=n ∧ j=n ∧ x<y)
        (tr (subR (column (· < n) n) (limits n w (x+1) n)))) i j ↔
    compareR (n+1) (append v n x) (append w n y) i j := by
  simp only [orR,compareR,limits,column,tr,subR,append]
  split_ifs <;> omega

theorem Kit.Valid.stitch (g : Kit.Valid k t) (hn : n < k) {x y : ℕ}
    (e : Represents k a (compareR n v w))
    (u : Represents k l (limits n v y n)) (z : Represents k r (limits n w (x+1) n)) :
    Represents k (Mini.stitch (t,a,l,r,n,x,y)).1
      (compareR (n+1) (append v n x) (append w n y)) := by
  have far := g.reverse (g.exclude (g.before hn hn) z)
  have p := g.either (g.either e u) (g.either (g.corner hn x y) far)
  exact p.congr fun i _ j _ => stitch_formula v w n x y i j

end GMP.Search.Mini

