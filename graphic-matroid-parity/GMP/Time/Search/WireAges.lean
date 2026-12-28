import GMP.Time.Search.WireRefine

/-!
# New left outlets are unavailable to every old source
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

variable {b : Site} {q : Ink} {E F : Pin → Prop} {τ : ℕ}

/-- A sink held in a splitting region is passed to the unmarked
children and the terminal leaves. These routes start on the left. -/
def inheritedOut (a b : Site) (q : Ink) (y : Pattern) (v : Pin) :=
  ∃ j, a.created b j ∧ a.held q (b.tree.parent j) ∧ b.directOut q y j false v

def Fresh (a b : Site) (τ : ℕ) := ∀ i, a.created b i → τ < b.tree.birth i

theorem inheritedOut.live {v : Pin} (x : a.inheritedOut b q y v) (t : a.Fresh b τ) :
    b.live v ∧ left v = true ∧ τ < b.born v := by
  obtain ⟨j,n,_,r,_,rfl⟩ := x
  exact ⟨⟨rfl,n.1⟩,rfl,t _ n⟩

theorem old_blocked (t : a.Fresh b c) :
    ¬b.delivers c f k (a.inheritedOut b q y) := by
  rintro ⟨v,⟨j,n,_,r,_,rfl⟩,x⟩
  have z := x.2.1.2.2.resolve_left Bool.false_ne_true
  exact (not_le.mpr (t j n)) z

theorem Outlets.old (h : a.Outlets N τ q y E) (g : a.Graft b) (t : a.Fresh b c)
    (e : ∀ v, F v ↔ E v ∨ a.inheritedOut b q y v) :
    b.delivers c f k F ↔ a.delivers c f k E := by
  rw [delivers_union _ e,g.delivers h.active]
  exact or_iff_left (old_blocked t)

theorem previous (g : a.Refines b) (h : b.Valid N K H) (u : b.row y) (p : validInk N q)
    (x : f ≤ N) (r : b.Current c) (m : b.tree.leaf j) (w : regionAt b.board b.tree j f) :
    b.delivers c f k (a.inheritedOut b q y) ↔
      a.created b j ∧ a.held q (b.tree.parent j) ∧ ¬b.held q j ∧ b.matched q y f k := by
  constructor
  · rintro ⟨v,⟨i,n,l,e⟩,u'⟩
    obtain ⟨d,z⟩ := (h.local_iff n.1 u p x).mp ⟨_,e,u'⟩
    obtain ⟨t,m',o⟩ := h.tiling.owner_path m n.1 w d.2.1
    cases t with
    | zero => change j = i at o; subst i; exact ⟨n,l,z⟩
    | succ t =>
      have q := h.tiling.proper_branch m.1 m'
      rw [o,(g.child_leaf _ n).2] at q
      omega
  rintro ⟨n,l,z⟩
  obtain ⟨v,d,w⟩ := (h.local_iff (c:=c) (r:=false) n.1 u p x).mpr
    ⟨⟨n.1,w,.inr (r j n.1)⟩,z⟩
  exact ⟨_,⟨_,n,l,d⟩,w⟩

end GMP.Search.Wire.Site

