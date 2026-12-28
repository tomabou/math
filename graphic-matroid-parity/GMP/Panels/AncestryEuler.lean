import GMP.Panels.AncestryBuild
import GMP.Panels.Bounded

/-!
# The checked Euler traversal

The first field of a tile is its owner below the artificial root.
Each opening visit writes the time of entry and inherits the owner.
The closing visit fills in the opposite end of the interval.
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

abbrev Tile := ℕ × ℕ × ℕ
abbrev Tiles := Array Tile
abbrev Context := Input × Chains
abbrev Cursor := Context × Token × Tiles

def emptyTile : Tile := (0,0,0)
def tile (a : Tiles) (x : ℕ) := a[x]?.getD emptyTile

def after (z : ℕ × ℕ) : Run Token :=
  branch (Cost.eq z.2 0) (fun _ => ret (false,z.1)) (fun _ => ret (true,z.2))

def event (z : ℕ × Cursor) : Run (Token × Tile) :=
  let t := z.2.2.1
  let x := t.2
  let a := z.2.2.2
  Cost.bind (parentAt (z.2.1.1,x)) fun p =>
  Cost.bind (Cost.read z.2.1.2.1 x 0) fun first =>
  Cost.bind (Cost.read z.2.1.2.2 x 0) fun next =>
  Cost.bind (Cost.read a p emptyTile) fun parent =>
  Cost.bind (Cost.read a x emptyTile) fun own =>
  branch (ret t.1)
    (fun _ =>
      Cost.bind (after (x,first)) fun f =>
      branch (Cost.eq p 0)
        (fun _ => ret (f,x,z.1,0))
        (fun _ => ret (f,parent.1,z.1,0)))
    (fun _ =>
      Cost.bind (after (p,next)) fun f =>
      ret (f,own.1,own.2.1,z.1))

def tick (z : ℕ × Cursor) : Run Cursor :=
  Cost.bind (event z) fun e =>
  let t := edit ((z.2.1,e.1),z.2.2.2) z.2.2.1.2 e.2
  ((t.1.1.1,t.1.1.2,t.1.2),t.2)

def tour (p : Building) : Run Cursor :=
  Cost.bind (Cost.mul 2 p.1.2) fun length =>
  Cost.bind (extend (p,length) p.1.2 emptyTile) fun q =>
  Commit.bounded tick (q.1.2,(q.1.1.1.1,q.1.1.2),(true,0),q.2)

variable {K : Type} [Field K] [DecidableEq K]

theorem after_expr : Expr K after := by certify_cost
theorem event_expr : Expr K event := by
  certify_cost [after_expr (K := K),parentAt_expr (F := K)]
theorem tick_checked : Checked K tick := by certify_cost [event_expr (K := K)]
theorem tour_checked : Checked K tour := by
  certify_cost [Commit.bounded_checked (tick_checked (K := K))]

variable {F : Tree} {d : Input} {c : Chains} {x : ℕ} {t : Token}

def note (F : Tree) (a : Tiles) (t : Token) (i : ℕ) : Tile :=
  let p := F.parent t.2
  let v := tile a t.2
  if t.1 then (if p = 0 then t.2 else (tile a p).1,i,0)
  else (v.1,v.2.1,i)

def stamp (F : Tree) (a : Tiles) (t : Token) (i : ℕ) :=
  a.setIfInBounds t.2 (note F a t i)

theorem after_eq (x y : ℕ) : after (x,y) = (Tree.following x y,2) := by
  by_cases e : y = 0 <;> simp [after,Tree.following,branch,Cost.eq,ret,e]

theorem Linked.event (ok : Fits d) (links : Linked ok.tree ok.tree.size c)
    (valid : t.2 < ok.tree.size) (a : Tiles) (i : ℕ) :
    let z := Ancestry.event (i,(d,c),t,a)
    z.1 = (ok.tree.advance t,note ok.tree a t i) ∧ z.2 ≤ 23 := by
  obtain ⟨s,x⟩ := t
  have h : c.1[x]? = some (ok.tree.first x) := links.head _ valid
  have k : c.2[x]? = some (ok.tree.sibling x) := links.next _ valid
  have e : parent d x = ok.tree.parent x := rfl
  cases s <;> by_cases zero : ok.tree.parent x = 0 <;>
    by_cases short : x < 2*d.1 <;>
      simp [Ancestry.event,parentAt_eq,Cost.read,Cost.bind,h,k,e,branch,ret,Cost.eq,
        after_eq,Tree.advance,note,tile,zero,short]

theorem Linked.tick (ok : Fits d) (links : Linked ok.tree ok.tree.size c)
    (valid : t.2 < ok.tree.size) (a : Tiles) (i : ℕ) :
    let z := Ancestry.tick (i,(d,c),t,a)
    z.1 = ((d,c),ok.tree.advance t,stamp ok.tree a t i) ∧ z.2 ≤ 25 := by
  obtain ⟨f,bound⟩ := links.event ok valid a i
  simp only [Ancestry.tick,Cost.bind,f,edit,Cost.write,stamp,true_and]
  omega

end GMP.Panels.Ancestry
