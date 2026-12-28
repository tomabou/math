import GMP.Time.Search.AtlasReach

/-!
# Aligned binary unions of side children
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

variable {t d k : ℕ}

theorem midpoint (p : Tree) (i d : ℕ) :
    p.path (p.path i d) d = p.path i (d+1) := by
  rw [Canopy.Tree.path,Canopy.Tree.path,Canopy.Tree.path,← Canopy.Tree.up_add,
    Nat.pow_succ,Nat.mul_two]

theorem double_step (q : 2^(d+1) < p.depth i) : 2^d < p.depth i := by
  rw [Nat.pow_succ] at q
  omega

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem halves (n : p.node i) (q : 2^(d+1) < p.depth i) :
    p.node (p.path i d) ∧ 2^d < p.depth (p.path i d) := by
  refine ⟨l.proper.ancestor n.2 (double_step q),?_⟩
  rw [Canopy.Tree.path,l.proper.distance n.2]
  rw [Nat.pow_succ] at q
  omega

theorem lower (n : p.node i) (q : 2^d < p.depth i) (h : regionAt s p i e) :
    regionAt s p (p.path i d) e :=
  l.up n q h

theorem halves_gap (n : p.node i) (q : 2^(d+1) < p.depth i) :
    difference s (block p i (d+1)) e ↔
      difference s (block p i d) e ∨ difference s (block p (p.path i d) d) e := by
  change (regionAt s p (p.path i (d+1)) e ∧ ¬regionAt s p i e) ↔
    (regionAt s p (p.path i d) e ∧ ¬regionAt s p i e) ∨
    (regionAt s p (p.path (p.path i d) d) e ∧ ¬regionAt s p (p.path i d) e)
  rw [midpoint]
  have a := l.lower (e:=e) n (double_step q)
  have v := l.halves n q
  have b := l.lower (e:=e) v.1 v.2
  rw [midpoint] at b
  constructor
  · rintro ⟨u,v⟩
    by_cases yes : regionAt s p (p.path i d) e
    · exact .inl ⟨yes,v⟩
    exact .inr ⟨u,yes⟩
  rintro (⟨u,v⟩|⟨u,v⟩)
  · exact ⟨b u,v⟩
  exact ⟨u,fun g => v (a g)⟩

theorem gap_off (n : p.node i) (q : 2^0 < p.depth i) :
    difference s (block p i 0) e ↔ ∃ j, Off p i 0 j ∧ regionAt s p j e := by
  rw [l.block_iff n q]
  simp

theorem off_down (n : p.node i) (q : 2^0 < p.depth i)
    (a : Off p i 0 j) (v : regionAt s p j e) : difference s (block p i 0) e :=
  (l.gap_off n q).mpr ⟨_,a,v⟩

end Tiling

end GMP.Search.Atlas

