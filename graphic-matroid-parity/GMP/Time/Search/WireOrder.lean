import GMP.Time.Search.WireRenew

/-!
# The two age directions and the order of relay installation
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

def Synchronous (a : Site) :=
  ∀ ⦃i j⦄, a.tree.node i → a.tree.node j → a.tree.parent i = a.tree.parent j →
    a.tree.birth i = a.tree.birth j

structure Ordered (u v : Pin) (x y : ℕ) : Prop where
  forward : left u = false → left v = false ∧ x ≤ y
  backward : left v = true → left u = true ∧ y ≤ x

variable {b : Site} {u v : Pin} {τ : ℕ}

theorem Synchronous.graft (l : a.Synchronous) (p : a.Graft b)
    (t : ∀ i, a.created b i → b.tree.birth i = τ) : b.Synchronous := by
  intro i j m n h
  by_cases x : a.tree.node i
  · have y := p.keep _ _ x n (h.symm.trans (p.parent _ x.2))
    rw [p.birth _ x.2,p.birth _ y.2]
    exact l x y ((p.parent _ x.2).symm.trans (h.trans (p.parent _ y.2)))
  have y : ¬ a.tree.node j := fun q =>
    x (p.keep _ _ q m (h.trans (p.parent _ q.2)))
  exact (t _ ⟨m,x⟩).trans (t _ ⟨n,y⟩).symm

namespace Valid

variable (g : Valid a N K H)
include g

theorem ancestor (n : a.tree.node i) (v : d < a.tree.depth i) :
    a.tree.birth (a.tree.up i d) ≤ a.tree.birth i := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have q := Nat.lt_of_succ_lt v
    exact (g.age _ (g.tiling.proper.ancestor n.2 q)
      (g.tiling.proper.ancestor n.2 v).1.ne').trans (ih q)

theorem ordered (t : a.Synchronous) (n : a.tree.node i) (e : a.Static i u v) :
    Ordered u v (a.born u) (a.born v) := by
  cases e with
  | link => exact ⟨fun h => by contradiction,fun h => by contradiction⟩
  | rise _ _ h => exact ⟨fun h => by contradiction,fun _ => ⟨rfl,g.age _ n h⟩⟩
  | select => exact ⟨fun h => ⟨h,le_rfl⟩,fun h => ⟨h,le_rfl⟩⟩
  | one _ _ _ o =>
    exact ⟨fun _ => ⟨rfl,(t o.node n o.above).le⟩,fun h => by contradiction⟩
  | low => exact ⟨fun _ => ⟨rfl,le_rfl⟩,fun h => by contradiction⟩
  | high x _ _ =>
    exact ⟨fun _ => ⟨rfl,g.ancestor n (double_step x.2)⟩,fun h => by contradiction⟩

theorem active (n : a.tree.node i) (e : a.Static i u v) : a.live u ∧ a.live v := by
  cases e with
  | link | select => exact ⟨⟨rfl,n⟩,rfl,n⟩
  | rise _ _ h => exact ⟨⟨rfl,n⟩,rfl,g.above n h⟩
  | one q _ _ o => exact ⟨⟨rfl,o.node⟩,rfl,n,q⟩
  | low q _ _ => exact ⟨⟨rfl,n,Nat.lt_of_succ_lt q.1,double_step q.2⟩,rfl,n,q⟩
  | high q _ _ =>
    have o := g.tiling.halves n q.2
    exact ⟨⟨rfl,o.1,Nat.lt_of_succ_lt q.1,o.2⟩,rfl,n,q⟩

end Valid

end GMP.Search.Wire.Site

