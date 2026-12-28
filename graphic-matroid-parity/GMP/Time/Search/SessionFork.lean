import GMP.Time.Search.SessionRoot

/-!
# Synchronous extension of all five child rows
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

def fork (z : Pad × ℕ × Canopy.Plan) : Run Pad :=
  Cost.bind (Cost.size z.1.2.1.1) fun n =>
  Cost.bind (Cost.frame Fast.install ((z.1.1.2,z.1.2.1,z.2),(z.1.1.1,n,z.2.2.1),z.1.2.2)) fun u =>
  Cost.bind (Cost.frame Canopy.fork (((u.2.1.1,u.1.1),u.2.2),u.1.2)) fun v =>
  ret (v.1.1,v.2,v.1.2)

theorem fork_checked : Checked Bit fork := by
  certify_cost [Fast.install_checked,Canopy.fork_checked]

variable {l : Canopy.Plan} {M : Multiset ℕ}

theorem Bound.child (g : Bound a N K H o m b) (h : a.tree.leaf i)
    (v : Balanced a.board K H (a.tree.shape i) M l.1) (u : a.Current l.2.1) :
    (a.expand i l).Current l.2.1 := by
  have p := Site.refinement (w:=l) g.valid.tiling h v
  intro j w
  by_cases y : a.tree.node j
  · rw [p.birth j y.2]
    exact u j y
  exact (Site.created_birth h.1 ⟨w,y⟩).le

theorem Bound.fork (g : Bound a N K H o m b) (h : a.tree.leaf i)
    (v : Balanced a.board K H (a.tree.shape i) M l.1) (u : a.Current l.2.1) :
    ∃ m' b' d, Session.fork (pad a m b,i,l) = (pad (a.expand i l) m' b',d) ∧
      Bound (a.expand i l) N K H (filled o a.board a.tree.count l.1) m' b' ∧
      d ≤ 2228+3690*VEB.layers N+65*a.height := by
  have y : Fast.Writes a.board N K H l.1 := ⟨g.valid.layout,v.valid⟩
  obtain ⟨b',r,eb,mb,cb⟩ := y.install g.recordsAt a.tree.count
  obtain ⟨m',t,em,mm,cm⟩ := g.records.fork h.1.2 l
  have p := Site.refinement (w:=l) g.valid.tiling h v
  refine ⟨m',b',1+(r+(t+0+1)+1)+1,?_,
    ⟨⟨g.valid.expand h v u,g.positive,mm⟩,
      g.index.split (v:=l) g.valid.layout g.valid.tiling h v,
      mb,g.columns,g.room,g.sync.graft p.toGraft (fun _ => Site.created_birth h.1)⟩,by omega⟩
  simp only [Session.fork,Cost.size,Cost.frame,Cost.bind,pad,g.records.size,eb,em,ret]
  rfl

end GMP.Search.Wire.Session

