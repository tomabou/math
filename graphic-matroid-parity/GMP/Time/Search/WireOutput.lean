import GMP.Time.Search.WireReceipt

/-!
# A sink records all future sources without revisiting old paths
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

open Cliff

def born (a : Site) (v : Pin) := a.tree.birth (group v).2

structure Outlets (a : Site) (N τ : ℕ) (q : Ink) (y : Pattern) (E : Pin → Prop) : Prop where
  row : a.row y
  ink : validInk N q
  active : ∀ v, E v → a.live v
  age : ∀ v, E v → (left v = false ↔ a.born v ≤ τ)
  sound : ∀ ⦃c f k⦄, GMP.Cluster.Valid N f → a.delivers c f k E → a.matched q y f k
  full : ∀ ⦃c f k i⦄, GMP.Cluster.Valid N f → a.Current c → a.tree.leaf i →
    regionAt a.board a.tree i f →
      (a.delivers c f k E ↔ ¬a.held q i ∧ a.matched q y f k)

variable {q : Ink} {v : Pin} {zs : List Zone} {E F : Pin → Prop} {τ : ℕ}

theorem live.home (x : a.live v) : a.tree.node (group v).2 := by
  cases v with
  | pole => contradiction
  | port | gate => exact x.2
  | span => exact x.2.1

theorem delivers_union (u : Pin → Prop) (x : ∀ v, u v ↔ E v ∨ F v) :
    a.delivers c f k u ↔ a.delivers c f k E ∨ a.delivers c f k F := by
  constructor
  · rintro ⟨v,j,y⟩
    exact ((x v).mp j).elim (fun r => .inl ⟨_,r,y⟩) (fun r => .inr ⟨_,r,y⟩)
  rintro (⟨v,j,y⟩|⟨v,j,y⟩)
  · exact ⟨v,(x v).mpr (.inl j),y⟩
  exact ⟨v,(x v).mpr (.inr j),y⟩

namespace Valid

variable (g : Valid a N K H)
include g

theorem fresh_iff (m : a.covers q zs) (u : a.row y) (p : validInk N q)
    (r : GMP.Cluster.Valid N f) (n : a.tree.leaf i) (h : regionAt a.board a.tree i f) :
    a.delivers c f k (a.freshOut q y zs) ↔ ¬a.held q i ∧ a.matched q y f k := by
  rw [delivers_union (E:=a.beams q y zs) (F:=a.points q y) (a.freshOut q y zs) (fun _ => Iff.rfl),
    g.beams_iff m u p r n h,g.points_iff u p r.2 n h]
  constructor
  · rintro (⟨x,y⟩|⟨_,v⟩)
    · exact ⟨fun z => x z.1,y⟩
    exact v
  intro v
  by_cases x : a.markedAt q i
  · exact .inr ⟨x,v⟩
  exact .inl ⟨x,v.2⟩

theorem receipt {o : Parcel.Directory} (idx : Indexed a.board N a.tree o)
    (m : a.covers q zs) (u : a.row y) (p : validInk N q) (age : a.Current τ) :
    a.Outlets N τ q y (a.freshOut q y zs) := by
  refine ⟨u,p,fun _ x => (g.fresh_live m x).1,?_,?_,?_⟩
  · intro v x
    have w := g.fresh_live m x
    exact iff_of_true w.2 (age _ w.1.home)
  · intro c f k r x
    have o := idx.locate _ r
    exact ((g.fresh_iff m u p r o.1 o.2).mp x).2
  exact fun _ _ _ _ r _ => g.fresh_iff m u p r

end Valid

end GMP.Search.Wire.Site

