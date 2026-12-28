import GMP.Time.Search.AtlasCover

/-!
# The first unmarked child is unique
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

structure Border (s : Store) (p : Tree) (a : Four) (i : ℕ) : Prop where
  active : branch s p a (p.parent i)
  node : p.node i
  clear : ¬marked s p a i

variable {a : Four}

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem child (r : p.node i) (h : p.child i j) : p.node j := by
  have u := l.proper.bound i r h.1
  exact ⟨h.1.trans_le h.2.1,h.2.2.trans_le u⟩

theorem below (r : p.node i) (h : 0 < p.base i) (q : regionAt s p i e) :
    ∃ j, p.node j ∧ p.parent j = i ∧ regionAt s p j e := by
  obtain ⟨k,⟨m,t⟩,_⟩ := l.partition i r h e q
  have kid : p.child i (p.base i + k) := ⟨h,by omega,by omega⟩
  have u := l.child r kid
  exact ⟨_,u,(l.proper.family _ _ r u).mpr kid,t⟩

theorem up_mark {d : ℕ} (r : p.node i) (h : d < p.depth i)
    (m : marked s p a i) : marked s p a (p.up i d) := by
  obtain ⟨t,z,u⟩ := m
  exact ⟨_,z,l.up r h u⟩

theorem border_lower (r : Border s p a i) (v : p.node j)
    (m : marked s p a j) (x : regionAt s p i e) (y : regionAt s p j e) :
    p.depth j < p.depth i := by
  by_contra! h
  apply r.clear
  have pos := l.pos r.node
  have u := l.up_mark v (show p.depth j-p.depth i < p.depth j by omega) m
  rwa [l.deeper v r.node y x h] at u

theorem border_le (r : Border s p a i) (v : Border s p a j)
    (x : regionAt s p i e) (y : regionAt s p j e) :
    p.depth j ≤ p.depth i := by
  rw [l.proper.rank _ v.node]
  exact l.border_lower r v.active.1 v.active.2.2 x (l.above v.active.1 v.node rfl y)

theorem border_unique (r : Border s p a i) (v : Border s p a j)
    (x : regionAt s p i e) (y : regionAt s p j e) : i = j :=
  l.unique r.node v.node (le_antisymm (l.border_le v r y x) (l.border_le r v x y)) x y

end Tiling

end GMP.Search.Atlas

