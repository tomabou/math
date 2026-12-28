import GMP.Time.Search.AtlasBorder

/-!
# Splitting the difference of two nested history regions
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

/-- A side child below the t-th parent of i (indexed from zero). -/
structure Off (p : Tree) (i t j : ℕ) : Prop where
  node : p.node j
  above : p.parent j = p.up i (t+1)
  side : j ≠ p.up i t

def block (p : Tree) (i d : ℕ) : Chain := (p.shape (p.path i d),p.shape i)

variable {t k d : ℕ}

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem off_excludes (n : p.node i) (h : t+1 < p.depth i) (v : Off p i t j)
    (q : regionAt s p j e) : ¬regionAt s p (p.up i t) e :=
  fun x => v.side (l.sibling (l.proper.ancestor n.2 h) v.node
    (l.proper.ancestor n.2 (Nat.lt_of_succ_lt h)) v.above rfl q x)

theorem off_exists (n : p.node i) (h : t+1 < p.depth i)
    (q : regionAt s p (p.up i (t+1)) e) (x : ¬regionAt s p (p.up i t) e) :
    ∃ j, Off p i t j ∧ regionAt s p j e := by
  obtain ⟨j,m,r,y⟩ := l.below (l.proper.ancestor n.2 h) (l.proper_branch n h) q
  exact ⟨_,⟨m,r,fun a => x (a ▸ y)⟩,y⟩

theorem off_gap (n : p.node i) (h : k < p.depth i) :
    (regionAt s p (p.up i k) e ∧ ¬regionAt s p i e) ↔
      ∃ t < k, ∃ j, Off p i t j ∧ regionAt s p j e := by
  classical
  constructor
  · rintro ⟨u,v⟩
    have found : ∃ t, regionAt s p (p.up i t) e := ⟨k,u⟩
    have low := Nat.find_min' found u
    have pos : Nat.find found ≠ 0 := by
      intro y
      have r := Nat.find_spec found
      rw [y] at r
      exact v r
    refine ⟨Nat.find found - 1,by omega,?_⟩
    apply l.off_exists n (by omega)
    · rw [Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec found
    exact Nat.find_min found (by omega)
  rintro ⟨t,r,j,v,x⟩
  have y := Nat.succ_le_of_lt r
  have q := y.trans_lt h
  exact ⟨l.in_chain n h y (l.above (l.proper.ancestor n.2 q) v.node v.above x),
    fun a => l.off_excludes n q v x (l.up n (Nat.lt_of_succ_lt q) a)⟩

theorem block_iff (n : p.node i) (h : 2^d < p.depth i) :
    difference s (block p i d) e ↔
      ∃ t < 2^d, ∃ j, Off p i t j ∧ regionAt s p j e :=
  l.off_gap n h

end Tiling

end GMP.Search.Atlas

