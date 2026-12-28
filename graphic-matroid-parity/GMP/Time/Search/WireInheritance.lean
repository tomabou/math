import GMP.Time.Search.WireSignal

/-!
# A previously admitted source enters only right ports at a split
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

def created (a b : Site) (j : ℕ) := b.tree.node j ∧ ¬a.tree.node j

def inheritedIn (a b : Site) (f : ℕ) (k : TypeId) (u : Pin) :=
  ∃ j, a.created b j ∧ regionAt b.board b.tree j f ∧
    u = b.terminalIn k j f true

variable {b : Site} {E F : Pin → Prop}

theorem Inlets.fork (u : a.Inlets c f k E) (g : a.Graft b)
    (age : ∀ i, a.created b i → c < b.tree.birth i)
    (edges : ∀ v, F v ↔ E v ∨ a.inheritedIn b f k v) : b.Inlets c f k F := by
  have col : b.col k := by rw [g.col]; exact u.col
  refine ⟨col,?_,?_,?_⟩
  · intro v h
    rcases (edges _).mp h with x|⟨j,n,r,rfl⟩
    · have z := u.legal _ x
      exact (g.carries (energized z)).mpr z
    exact ⟨rfl,⟨n.1,r,.inl rfl⟩,rfl,rfl⟩
  · intro v h
    rcases (edges _).mp h with x|⟨j,n,r,rfl⟩
    · have z := u.legal _ x
      obtain ⟨i,r,rfl⟩ := u.ports _ x
      have n : a.tree.node i := (energized z).2
      exact ⟨i,r,(g.terminal n.2 _ _ _).symm⟩
    exact ⟨j,true,rfl⟩
  intro R beginAt step
  have prev := u.complete R
    (fun v h => beginAt v ((edges v).mpr (.inl h)))
    (fun n e => step (g.node n) (g.toPrefix.static n e))
  refine ⟨col,?_,step⟩
  intro i r x
  by_cases n : a.tree.node i
  · change R (b.terminalIn k i f r)
    rw [g.terminal n.2]
    exact prev.ports _ _ ((g.here n).mp x)
  have m : a.created b i := ⟨x.1,n⟩
  have t := x.2.2.resolve_right (not_le.mpr (age i m))
  subst r
  exact beginAt _ ((edges _).mpr (.inr ⟨_,m,x.2.1,rfl⟩))

theorem created_iff {w : Canopy.Plan} (h : a.tree.node i) :
    a.created (a.expand i w) j ↔ ∃ t < 5, j = a.tree.count+t := by
  constructor
  · rintro ⟨m,n⟩
    exact (Canopy.Tree.cases_node (i:=i) (v:=w) m).resolve_left n
  rintro ⟨t,c,rfl⟩
  exact ⟨Canopy.Tree.new_range c h.2,fun n => by have := n.2; omega⟩

theorem created_birth {w : Canopy.Plan} (h : a.tree.node i)
    (n : a.created (a.expand i w) j) : (a.expand i w).tree.birth j = w.2.1 := by
  obtain ⟨t,c,rfl⟩ := (created_iff h).mp n
  simp only [expand,Canopy.Tree.birth,Canopy.Tree.entered _ _ _ c]

end GMP.Search.Wire.Site

