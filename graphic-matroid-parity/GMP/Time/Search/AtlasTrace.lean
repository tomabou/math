import GMP.Time.Search.AtlasParent

/-!
# Every region containing a rank lies on its current owner path
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem deeper (a : p.node i) (b : p.node j) (h : regionAt s p i e)
    (g : regionAt s p j e) (d : p.depth j ≤ p.depth i) :
    p.up i (p.depth i-p.depth j) = j := by
  have u := l.pos b
  have t : p.depth i-p.depth j < p.depth i := by omega
  exact l.unique (l.proper.ancestor a.2 t) b
    (by rw [l.proper.distance a.2]; omega) (l.up a t h) g

theorem proper_branch (a : p.node i) {t : ℕ} (d : t+1 < p.depth i) :
    0 < p.base (p.up i (t+1)) := by
  have q := l.proper.ancestor a.2 d
  have w := l.proper.ancestor a.2 (Nat.lt_of_succ_lt d)
  exact ((l.proper.family _ _ q w).mp rfl).1

theorem owner_path (a : p.leaf i) (b : p.node j) (h : regionAt s p i e)
    (g : regionAt s p j e) :
    ∃ t < p.depth i, p.up i t = j := by
  have pos := l.pos a.1
  have pos' := l.pos b
  by_cases d : p.depth j ≤ p.depth i
  · exact ⟨_,by omega,l.deeper a.1 b h g d⟩
  have up := l.deeper b a.1 g h (le_of_not_ge d)
  generalize y : p.depth j-p.depth i = n at up
  cases n with
  | zero => omega
  | succ n =>
    have q := l.proper_branch b (show n+1 < p.depth j by omega)
    rw [up,a.2] at q
    omega

theorem in_chain {t k : ℕ} (a : p.node i) (d : k < p.depth i)
    (w : t ≤ k) (h : regionAt s p (p.up i t) e) :
    regionAt s p (p.up i k) e := by
  have q := l.proper.ancestor a.2 (w.trans_lt d)
  have m : k-t < p.depth (p.up i t) := by rw [l.proper.distance a.2]; omega
  have r := l.up q m h
  rwa [← Canopy.Tree.up_add,Nat.add_sub_of_le w] at r

end Tiling

end GMP.Search.Atlas

