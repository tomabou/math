import GMP.Time.Search.AtlasIndex

/-!
# Unique downward routing of a rank at each branch
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem sibling {a : ℕ} (r : p.node a) (u : p.node i) (v : p.node j)
    (x : p.parent i = a) (y : p.parent j = a)
    (h : regionAt s p i e) (g : regionAt s p j e) : i = j := by
  obtain ⟨z,t,d⟩ := (l.proper.family a i r u).mp x
  obtain ⟨_,t',d'⟩ := (l.proper.family a j r v).mp y
  have one := l.partition _ r z e (l.above r u x h)
  have eq := one.unique (y₁:=i-p.base a) (y₂:=j-p.base a)
    ⟨by omega,by rw [Nat.add_sub_of_le t]; exact h⟩
    ⟨by omega,by rw [Nat.add_sub_of_le t']; exact g⟩
  omega

theorem pos (a : p.node i) : 0 < p.depth i :=
  Nat.pos_of_ne_zero (fun v => a.1.ne' ((l.proper.depth_zero a.2).mp v))

theorem up {t : ℕ} (a : p.node i) (d : t < p.depth i) (h : regionAt s p i e) :
    regionAt s p (p.up i t) e := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact l.above (l.proper.ancestor a.2 d)
      (l.proper.ancestor a.2 (Nat.lt_of_succ_lt d)) rfl (ih (Nat.lt_of_succ_lt d))

theorem unique {i j : ℕ} (u : p.node i) (v : p.node j) (w : p.depth i = p.depth j)
    (h : regionAt s p i e) (g : regionAt s p j e) : i = j := by
  by_cases d : p.depth i = 1
  · have a := l.proper.top u
    have b := l.proper.top v
    rw [d] at a
    rw [← w,d] at b
    exact a.trans b.symm
  have m : i ≠ 1 := fun eq => d (eq ▸ l.proper.root_depth)
  have n : j ≠ 1 := fun eq => d (w.trans (eq ▸ l.proper.root_depth))
  have x := (l.proper.parent u m).1
  have y := (l.proper.parent v n).1
  have v' : p.depth (p.parent i) = p.depth (p.parent j) := by
    rw [l.proper.shrink u.2,l.proper.shrink v.2,w]
  have r := unique x y v' (l.above x u rfl h) (l.above y v rfl g)
  exact l.sibling x u v rfl r.symm h g
termination_by p.depth i
decreasing_by rw [l.proper.shrink u.2]; have := l.pos u; omega

end Tiling

end GMP.Search.Atlas

