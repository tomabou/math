import GMP.Panels.AncestryRun
import GMP.Panels.Columns

/-!
# Conversion to cut and raw-position records

The caller retains the frozen input. The traversal arrays and
intermediate tiles are not required after projection.
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

abbrev Source := Input × Tiles

def cutAt (d : Input) (a : Tiles) (i : ℕ) : CutAt :=
  let r := row d i
  let v := tile a i
  (r.base,r.parent,v.1,v.2.1,v.2.2)

def rawAt (d : Input) (a : Tiles) (i : ℕ) : RawAt :=
  let r := row d i
  let v := tile a (2*d.1+i)
  (r.smallest,if r.smallest = 0 then 0 else v.1,v.2.1)

def makeCut (z : Source × ℕ) : Run CutAt :=
  Cost.bind (Cost.read z.1.1.2 z.2 Row.blank) fun r =>
  Cost.bind (Cost.read z.1.2 z.2 emptyTile) fun v =>
  ret (r.base,r.parent,v.1,v.2.1,v.2.2)

def makeRaw (z : Source × ℕ) : Run RawAt :=
  Cost.bind (Cost.read z.1.1.2 z.2 Row.blank) fun r =>
  Cost.bind (Cost.mul 2 z.1.1.1) fun j =>
  Cost.bind (Cost.add j z.2) fun i =>
  Cost.bind (Cost.read z.1.2 i emptyTile) fun v =>
  branch (Cost.eq r.smallest 0)
    (fun _ => ret (r.smallest,0,v.2.1)) (fun _ => ret (r.smallest,v.1,v.2.1))

def pack (z : Source) : Run (Input × Charts) :=
  Cost.bind (Cost.mul 2 z.1.1) fun n =>
  Cost.bind (Columns.create makeCut CutAt.blank (z,n)) fun q =>
  let y := frame (Columns.create makeRaw RawAt.blank) (q.2,q.1,q.1.1.1)
  ((y.1.2.1.1,y.1.1,y.1.2.2),y.2)

def setup (d : Input) : Run (Input × Charts) :=
  Cost.bind (build d) fun c =>
  Cost.bind (tour c) fun p =>
  pack (p.1.1,p.2.2)

variable {K : Type} [Field K] [DecidableEq K]

theorem makeCut_expr : Expr K makeCut := by certify_cost
theorem makeRaw_expr : Expr K makeRaw := by certify_cost
omit [Field K] [DecidableEq K] in
theorem cutScalar : Scalar K CutAt := by certify_cost
omit [Field K] [DecidableEq K] in
theorem rawScalar : Scalar K RawAt := by certify_cost
theorem pack_checked : Checked K pack := by
  certify_cost [Columns.create_checked makeCut CutAt.blank (cutScalar (K := K)) makeCut_expr,
    Checked.frame (W := Array CutAt)
      (Columns.create_checked makeRaw RawAt.blank (rawScalar (K := K)) makeRaw_expr)]

theorem setup_checked : Checked K setup := by
  certify_cost [build_checked (K := K),tour_checked (K := K),pack_checked (K := K)]

variable {F : Tree} {d : Input} {a : Tiles}

theorem makeCut_eq (d : Input) (a : Tiles) (i : ℕ) :
    makeCut ((d,a),i) = (cutAt d a i,4) := rfl

theorem makeRaw_eq (d : Input) (a : Tiles) (i : ℕ) :
    makeRaw ((d,a),i) = (rawAt d a i,10) := by
  by_cases e : (row d i).smallest = 0 <;>
    simp only [makeRaw,Cost.bind,Cost.read,Cost.mul,Cost.add,branch,Cost.eq,ret,rawAt,
      tile,row] at * <;> simp [e]

structure Layout (d : Input) (a : Tiles) (c : Charts) : Prop where
  cuts : c.1.size = 2*d.1
  raws : c.2.size = d.1
  nodes : ∀ i < 2*d.1, cut c i = cutAt d a i
  points : ∀ i < d.1, raw c i = rawAt d a i

theorem pack_spec (d : Input) (a : Tiles) :
    let z := pack (d,a)
    z.1.1 = d ∧ Layout d a z.1.2 ∧ z.2 ≤ 9+39*d.1 := by
  obtain ⟨same,u,cost⟩ := Columns.result (p := makeCut) (x := (d,a))
    (n := 2*d.1) (c := 4) CutAt.blank (fun i _ => by rw [makeCut_eq])
  obtain ⟨stable,v,pay⟩ := Columns.result (p := makeRaw) (x := (d,a))
    (n := d.1) (c := 10) RawAt.blank (fun i _ => by rw [makeRaw_eq])
  simp only [pack,Cost.bind,Cost.mul,frame,same,stable,true_and]
  refine ⟨⟨u.size,v.size,?_,?_⟩,by omega⟩
  · intro i bound
    rw [cut,u.get i bound,makeCut_eq]
    rfl
  · intro i bound
    rw [raw,v.get i bound,makeRaw_eq]
    rfl

end GMP.Panels.Ancestry
