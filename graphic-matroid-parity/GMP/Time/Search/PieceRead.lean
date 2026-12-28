import GMP.Time.Search.PieceContact

/-!
# Constant-time preparation of each little-graph record
-/

namespace GMP.Search.Wire.Piece

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Vectors
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Array2}

abbrev Bank := Mini.Kit × Array2
abbrev Input := (Print.Request × Bank) × Piece

def old (z : ℕ × ℕ) :=
  Cost.branch (Cost.lt z.1 z.2) (fun _ => ret 1) (fun _ => ret 0)

def record (z : Input) : Run Mini.Sample :=
  let p := z.2
  let l := z.1.1
  let v := l.1.2
  let j := v.1.1
  Cost.bind (Canopy.row (l.1.1.2,l.2)) fun r =>
  Cost.bind (old (p.1.2.2.2,r.2.2.1.1)) fun t =>
  Cost.bind (Cost.read l.1.1.1.1.2.1 p.2.2.1.2 (0,0)) fun e =>
  Cost.bind (column (z.1.2.1,j,p.2.2.1.1)) fun c =>
  Cost.bind (use (z.1.2.2,j,v.2,p.2.2.2.1)) fun b =>
  Cost.branch (ret p.2.1)
    (fun _ => ret ((e,p.2.2.2.2),(c,0,0,t),p.1.2.1,p.1.2.2.1))
    (fun _ => ret ((e,p.2.2.2.2),(0,b.1,b.2,t),p.1.2.1,p.1.2.2.1))

theorem old_expr : Expr Bit old := by certify_cost
theorem record_expr : Expr Bit record := by
  certify_cost [Canopy.row_expr,old_expr,column_expr,use_expr]

structure Loaded (a : Site) (K n : ℕ) (v : Mini.Kit) (r : Array2) : Prop where
  kit : Mini.Kit.Valid n v
  masks : Accurate a.film.1 K r
  width : a.base*4 ≤ n

theorem old_spec (p : Piece) (i : ℕ) : old (p.time,i) = (age i p,2) := by
  simp only [old,Cost.branch,Cost.lt,decide_eq_true_eq,age,ret]
  split_ifs <;> rfl

theorem record_spec (g : Print.Given a N K H i m) (w : Loaded a K n v r) (h : Valid a N p) :
    (record ((Print.request a m i,v,r),p)).1 = copy a i p ∧
    (record ((Print.request a m i,v,r),p)).2 ≤ 177 := by
  obtain ⟨k,_,c⟩ := column_spec w.kit g.positive w.width h.col
  obtain ⟨y,d⟩ := w.masks.read g.positive g.valid.bound h.site
  have e := old_spec p (a.tree.birth i)
  simp only [time,Canopy.Tree.birth] at e
  simp only [Site.site,Site.base,col,row] at k c y d
  simp only [record,Print.request,Cost.bind,Cost.read,g.records.row g.node.2,e,k,y]
  constructor
  · simp only [Cost.branch,ret,copy,sample,src,col,row,rank,level,key,path,cut,Canopy.Tree.birth]
    by_cases hp : p.2.1 = true <;> simp only [hp,ite_true]
    rfl
  simp only [Cost.branch,ret]
  cases p.2.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

end GMP.Search.Wire.Piece

