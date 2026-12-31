import Rank2.Forest.BfsSnapshot

/-! Building the actual trees from the output records. Component
membership determines the harmless off-component entries as well. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

variable {I : Type} {F : Atlas m I} {P : Plan F} {h : P.Legal}

namespace Snapshot

variable (a : Snapshot h) (r : P.Roots)

def parent (v : Fin m) :=
  if (a.names v).root = r.val then (a.names v).parent else r.val

def depth (v : Fin m) :=
  if (a.names v).root = r.val then (a.names v).depth else 0

theorem parent_eq : a.parent r = prev P.link r.val := by
  funext v
  by_cases h : Reach P.link r.val v
  · rw [parent,ite_eq_left ((a.exact.members _ r.property.2 _).mp h)]
    exact a.exact.previous r.property.2 h
  · rw [parent,ite_eq_right (mt (a.exact.members _ r.property.2 _).mpr h),
      prev,dite_eq_right (fun hh => h hh.1)]

theorem depth_eq : a.depth r = dist P.link r.val := by
  funext v
  by_cases h : Reach P.link r.val v
  · rw [depth,ite_eq_left ((a.exact.members _ r.property.2 _).mp h)]
    exact a.exact.distance r.property.2 h
  · rw [depth,ite_eq_right (mt (a.exact.members _ r.property.2 _).mpr h),
      Graph.dist,dite_eq_right h]

def fresh : Tree (P.area r) where
  root := r.val
  parent := a.parent r
  depth := a.depth r
  mem := (Graph.tree P.link r.val).mem
  rooted := by rw [parent_eq]; exact (Graph.tree P.link r.val).rooted
  base := by rw [depth_eq]; exact (Graph.tree P.link r.val).base
  stays := by rw [parent_eq]; exact (Graph.tree P.link r.val).stays
  up := by rw [parent_eq,depth_eq]; exact (Graph.tree P.link r.val).up

theorem eq_of_parts {B : Support m} {T U : Tree B}
    (hr : T.root = U.root) (hp : T.parent = U.parent) (hd : T.depth = U.depth) :
    T = U := by
  cases T
  cases U
  congr

theorem fresh_eq : a.fresh r = Graph.tree P.link r.val :=
  eq_of_parts rfl (a.parent_eq r) (a.depth_eq r)

noncomputable def tree : Tree (P.area r) :=
  if hc : (a.index r).keep then (a.same r hc) ▸ F.tree _
  else a.fresh r

theorem tree_eq : a.tree r = P.tree r := by
  by_cases hc : (a.index r).keep = true
  · rw [tree,dite_eq_left hc]
    exact (h.same_tree (a.same r hc)).symm
  have hnone : ¬ ∃ i, F.set i = P.area r := by
    rintro ⟨i,hi⟩
    exact hc (a.kept r hi)
  rw [tree,dite_eq_right hc,fresh_eq,Plan.tree,Plan.preserve,dite_eq_right hnone]

end Snapshot

end Rank2.Forest.Bfs
