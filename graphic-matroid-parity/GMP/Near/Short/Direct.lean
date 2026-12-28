import GMP.Near.Short.Coordinates

/-!
# Complete interpretation of the short-list chart
-/

namespace GMP.Near.Short

open GMP.Near.Bins

variable {y : Feed} {z : Depot} {L : Library} {b u i j t n : ℕ}

theorem Charted.owner_lt (h : Charted y z L b) (hu : Cluster.Valid (count y.1.1) u) :
    u < owners (file z) :=
  h.labels.labels.count.symm ▸ Nat.lt_succ_of_le hu.2

theorem Charted.contains (h : Charted y z L b) (hu : Cluster.Valid (count y.1.1) u)
    (sm : small y.1.1 u = true) :
    Near.contains y.1.1 u i ↔ ∃ j < Short.extent L u, (name L u j).1 = i := by
  obtain ⟨_,layout⟩ := h.layout
  have empty := (layout.direct _ hu sm).1
  have leaf : Near.contains y.1.1 u i ↔ member y.1.1 u i := by
    refine ⟨?_,fun m => ⟨u,.refl,m⟩⟩
    rintro ⟨v,path,m⟩
    rcases path.cases_head with eq | ⟨w,edge,_⟩
    · exact eq.symm ▸ m
    rw [arc,empty] at edge
    exact (edge.1 (edge.2.elim id id)).elim
  have fit := h.owner_lt hu
  rw [leaf,member_iff h.stock h.labels fit,← h.extent hu sm]
  exact exists_congr fun j => and_congr_right fun hj => by rw [h.label fit hj]

theorem Charted.index (h : Charted y z L b) (hu : u < owners (file z)) (ht : t < 4)
    (fit : y.2.1 ≤ 2^n) : Micro.Keys n (Short.extent L u) (key L u t) :=
  ⟨fun _ hi => (h.bounded hu hi ht).trans_le fit,fun _ _ => h.sort hu ht⟩

theorem Charted.compare (h : Charted y z L b) (hu : u < owners (file z))
    (hi : i < Short.extent L u) (ht : t < 4) {x p : ℕ}
    (cut : Micro.Boundary (Short.extent L u) (key L u t) x p) :
    rankAt L u i t < p ↔ valueAt L u i t < x := by
  rw [cut.cut _ (h.place hu hi ht).1,h.select hu hi ht]

theorem Charted.first (h : Charted y z L b) (hu : u < owners (file z))
    (pos : 0 < Short.extent L u) :
    (name L u 0).1 = representative z u :=
  h.label hu pos

theorem Charted.span (h : Charted y z L b) (u : ℕ) (hu : u < L.1.size) :
    Short.extent L u ≤ Bins.first z.1.2 (u+1)-Bins.first z.1.2 u :=
  h.limit (hu.trans_eq h.size)

end GMP.Near.Short
