import GMP.Near.Short.Occurrence

/-!
# Reading a short chart

The size guarantee counts registrations. In particular it applies
to the stored array even in the presence of duplicates.
-/

namespace GMP.Near.Short

open GMP.Near.Bins

def entry (L : Library) (u : ℕ) := L.1[u]?.getD (0,0)
def extent (L : Library) (u : ℕ) := (entry L u).2
def offset (L : Library) (u : ℕ) := (entry L u).1
def name (L : Library) (u j : ℕ) := L.2.1[offset L u+j]?.getD blank
def key (L : Library) (u t j : ℕ) := axis (L.2.2[offset L u+j]?.getD zero) t

structure Charted (y : Feed) (z : Depot) (L : Library) (b : ℕ) : Prop where
  layout : ∃ d, Layout y.1.1 y.1.2.size d b
  stock : Stock z
  labels : Records y (file z)
  data : Listed (y.1.1,z) L

variable {y : Feed} {z : Depot} {L : Library} {b u j : ℕ}

theorem Charted.size (h : Charted y z L b) : L.1.size = owners (file z) := h.data.heads.size

theorem Charted.len (h : Charted y z L b) : L.2.1.size = Bins.length z := h.data.points.size

theorem Charted.entry (h : Charted y z L b) (hu : u < owners (file z)) :
    Short.entry L u = title ((y.1.1,z),u) := by
  rw [Short.entry,h.data.heads.cell _ hu,Option.getD_some]

theorem Charted.offset (h : Charted y z L b) (hu : u < owners (file z)) :
    Short.offset L u = first z.1.2 u := by
  rw [Short.offset,h.entry hu]
  rfl

theorem Charted.limit (h : Charted y z L b) (hu : u < owners (file z)) :
    extent L u ≤ number z.1.2 u := by
  simp only [extent,h.entry hu,title]
  split_ifs <;> omega

theorem Charted.positive (h : Charted y z L b) (hu : u < owners (file z))
    (pos : 0 < extent L u) :
    Cluster.Valid (count y.1.1) u ∧ small y.1.1 u = true ∧ extent L u = number z.1.2 u := by
  have bound := h.labels.labels.count
  simp only [extent,h.entry hu,title] at pos ⊢
  split_ifs at pos ⊢
  all_goals first | omega | exact ⟨⟨by omega,by omega⟩,by assumption,rfl⟩

theorem Charted.extent (h : Charted y z L b) (hu : Cluster.Valid (count y.1.1) u)
    (sm : small y.1.1 u = true) : Short.extent L u = number z.1.2 u := by
  have fit : u < owners (file z) := h.labels.labels.count.symm ▸ Nat.lt_succ_of_le hu.2
  simp only [Short.extent,h.entry fit,title,ite_eq_right (Nat.ne_of_gt hu.1),sm,ite_true]

theorem Charted.bound (h : Charted y z L b) (hu : u < owners (file z)) :
    Short.extent L u ≤ b := by
  by_cases pos : 0 < Short.extent L u
  · obtain ⟨valid,sm,eq⟩ := h.positive hu pos
    obtain ⟨_,layout⟩ := h.layout
    rw [eq]
    exact (total_injection h.stock h.labels hu).trans (layout.direct u valid sm).2
  omega

theorem Charted.members (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) :
    name L u j =
      point ((y.1.1,z),first z.1.2 u+j) := by
  have low := (in_order (hj.trans_le (h.limit hu))).trans_le (h.stock.ready.bound hu)
  rw [name,h.offset hu,h.data.points.cell _ low,Option.getD_some]

theorem Charted.label (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) :
    (name L u j).1 = Bins.row (file z) (occur z u j) := by
  rw [h.members hu hj]
  rfl

end GMP.Near.Short
