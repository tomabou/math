import GMP.Time.Search.AtlasSide

/-!
# The boundary route test for an unbranched segment
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff

variable {a : Four} {t k h d : ℕ}

namespace Segment

variable (w : Segment s p a h i d) (l : Tiling s K H p)
include w l

theorem clear (x : t < 2^d) (v : Off p i t j) : ¬marked s p a j := by
  rintro ⟨r,_,u⟩
  have q := (Nat.succ_le_of_lt x).trans_lt w.depth
  have y : noted s p a (p.path i d) r :=
    l.in_chain w.node w.depth (Nat.succ_le_of_lt x)
      (l.above (l.proper.ancestor w.node.2 q) v.node v.above u)
  have z := tested.mpr y
  rw [← w.same] at z
  exact l.off_excludes w.node q v u (l.up w.node (Nat.lt_of_succ_lt q) (tested.mp z))

theorem border (x : t < 2^d) (v : Off p i t j) : Border s p a j := by
  refine ⟨?_,v.node,w.clear l x v⟩
  rw [v.above]
  have r := (Nat.succ_le_of_lt x).trans_lt w.depth
  exact ⟨l.proper.ancestor w.node.2 r,l.proper_branch w.node r,
    l.up_mark w.node r w.active⟩

theorem fromParent (v : Border s p a j)
    (y : p.parent j ∈ parents p (false,i,d)) :
    ∃ t < 2^d, Off p i t j := by
  change _ ∈ (List.range' 1 (2^d)).map (p.up i) at y
  obtain ⟨r,z,m⟩ := List.mem_map.mp y
  obtain ⟨t,q,f⟩ := List.mem_range'.mp z
  rw [f,one_mul,Nat.add_comm] at m
  refine ⟨_,q,v.node,m.symm,?_⟩
  intro u
  apply v.clear
  rw [u]
  exact l.up_mark w.node (q.trans w.depth) w.active

theorem covered : difference s (block p i d) e ↔
    ∃ j, Border s p a j ∧ regionAt s p j e ∧ p.parent j ∈ parents p (false,i,d) := by
  rw [l.block_iff w.node w.depth]
  constructor
  · rintro ⟨t,x,j,v,q⟩
    refine ⟨j,w.border l x v,q,?_⟩
    rw [v.above]
    exact List.mem_map.mpr ⟨_,List.mem_range'.mpr ⟨_,x,by omega⟩,rfl⟩
  rintro ⟨j,v,q,x⟩
  obtain ⟨t,z,u⟩ := w.fromParent l v x
  exact ⟨t,z,j,u,q⟩

end Segment

end GMP.Search.Atlas

