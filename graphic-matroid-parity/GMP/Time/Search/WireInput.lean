import GMP.Time.Search.WireComplete

/-!
# Entering the row of the current owner
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

/-- A set of arcs incident with a fixed source. -/
structure Inlets (a : Site) (c f : ℕ) (k : TypeId) (E : Pin → Prop) : Prop where
  col : a.col k
  legal : ∀ u, E u → a.carries c f k u
  ports : ∀ u, E u → ∃ i r, u = .port a.site i r k (a.directTag i f)
  complete : ∀ R : Pin → Prop, (∀ u, E u → R u) →
    (∀ {i u v}, a.tree.node i → a.Static i u v → R u → R v) → Delivery a c f k R

def terminalIn (a : Site) (k : TypeId) (i f : ℕ) (r : Bool) :=
  Pin.port a.site i r k (a.directTag i f)

def Current (a : Site) (c : ℕ) := ∀ j, a.tree.node j → a.tree.birth j ≤ c

namespace Valid

variable (w : Valid a N K H)
include w

theorem rise (kc : a.col k) (fN : f ≤ N) (n : a.tree.node i) (x : regionAt a.board a.tree i f)
    (t : d < a.tree.depth i) {R : Pin → Prop} (fresh : R (a.terminalIn k i f false))
    (step : ∀ {i u v}, a.tree.node i → a.Static i u v → R u → R v) :
    R (a.terminalIn k (a.tree.up i d) f false) := by
  induction d with
  | zero => exact fresh
  | succ d ih =>
    have q := Nat.lt_of_succ_lt t
    have m := w.tiling.proper.ancestor n.2 q
    have h : a.tree.parent (a.tree.up i d) ≠ 0 :=
      (w.tiling.proper.ancestor n.2 t).1.ne'
    have v := step m (.rise kc (tag_price a.board (a.place (a.tree.up i d)) f).1 h) (ih q)
    change R (.port a.site _ false k (a.kind _ (a.directTag _ f))) at v
    rw [w.conveys m h fN (w.tiling.up n q x)] at v
    exact v

theorem enter (kc : a.col k) (fN : f ≤ N)
    (n : a.tree.leaf i) (x : regionAt a.board a.tree i f) (age : a.Current c) :
    a.Inlets c f k (· = a.terminalIn k i f false) := by
  refine ⟨kc,?_,?_,?_⟩
  · rintro _ rfl
    exact ⟨rfl,⟨n.1,x,.inr (age i n.1)⟩,rfl,rfl⟩
  · rintro _ rfl
    exact ⟨_,_,rfl⟩
  intro R begins step
  refine ⟨kc,?_,step⟩
  rintro j r ⟨m,y,_⟩
  obtain ⟨d,t,rfl⟩ := w.tiling.owner_path n m x y
  have v := w.rise kc fN n.1 x t (begins _ rfl) step
  cases r with
  | false => exact v
  | true => exact step m (.link kc (tag_price _ _ _).1) v

end Valid

end GMP.Search.Wire.Site

