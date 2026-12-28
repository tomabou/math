import GMP.Time.Search.WireInput

/-!
# History prefixes preserve the immutable part of every row
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

structure Prefix (a b : Site) : Prop where
  board : b.board = a.board
  film : b.film = a.film
  height : b.height = a.height
  count : a.tree.count ≤ b.tree.count
  proper : a.tree.Proper
  shape : ∀ i < a.tree.count, b.tree.shape i = a.tree.shape i
  depth : ∀ i < a.tree.count, b.tree.depth i = a.tree.depth i
  parent : ∀ i < a.tree.count, b.tree.parent i = a.tree.parent i
  birth : ∀ i < a.tree.count, b.tree.birth i = a.tree.birth i

def expand (a : Site) (i : ℕ) (w : Canopy.Plan) := {a with tree := a.tree.split i w}

theorem expand_prefix (v : a.tree.Proper) (i : ℕ) (w : Canopy.Plan) :
    a.Prefix (a.expand i w) := by
  unfold expand
  refine ⟨rfl,rfl,rfl,by simp [Canopy.Tree.split_count],v,
    fun _ => Canopy.Tree.shape_old,fun _ => Canopy.Tree.depth_old,
    fun _ => Canopy.Tree.parent_old,?_⟩
  intro j n
  by_cases e : i = j
  · subst j; rw [Canopy.Tree.birth,Canopy.Tree.split_self n]; rfl
  rw [Canopy.Tree.birth,Canopy.Tree.inherited n e]
  rfl

namespace Prefix

variable {b : Site} (p : a.Prefix b)
include p

theorem site : b.site = a.site := congrArg Prod.snd p.film

theorem node (n : a.tree.node i) : b.tree.node i := ⟨n.1,n.2.trans_le p.count⟩

theorem row : b.row = a.row := by unfold Site.row base; rw [p.film]
theorem col : b.col = a.col := by unfold Site.col base; rw [p.film]

theorem room (n : a.tree.node i) : b.room i d ↔ a.room i d := by
  unfold Site.room; rw [p.height,p.depth _ n.2]

theorem place (n : i < a.tree.count) : b.place i = a.place i := p.shape _ n

theorem region (n : i < a.tree.count) : regionAt b.board b.tree i = regionAt a.board a.tree i := by
  rw [regionAt,p.board,p.shape _ n,regionAt]

theorem up (n : i < a.tree.count) (d : ℕ) : b.tree.up i d = a.tree.up i d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Canopy.Tree.up,ih,p.parent _ (p.proper.closed.up n _)]

theorem path (n : i < a.tree.count) (d : ℕ) : b.tree.path i d = a.tree.path i d :=
  p.up n _

theorem band (n : i < a.tree.count) (d : ℕ) : b.band i d = a.band i d := by
  unfold Site.band block
  rw [p.path n,p.shape _ (p.proper.closed.path n _),p.shape _ n]

theorem here (n : a.tree.node i) {r : Bool} : b.here c f i r ↔ a.here c f i r := by
  unfold Site.here openAt
  rw [p.region n.2,p.birth _ n.2]
  exact and_congr (iff_of_true (p.node n) n) Iff.rfl

end Prefix

end GMP.Search.Wire.Site

