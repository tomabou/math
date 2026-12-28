import GMP.Near.Short.Chart

/-!
# Independent sorted orders at a small vertex
-/

namespace GMP.Near.Short

open GMP.Near.Bins

def rankAt (L : Library) (u j t : ℕ) := axis (name L u j).2.2 t
def valueAt (L : Library) (u j t : ℕ) := axis (name L u j).2.1 t

variable {y : Feed} {z : Depot} {L : Library} {b u i j t : ℕ}

theorem Charted.local_rank (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) (ht : t < 4) :
    rankAt L u j t = positionOf z.1.2 t (occur z u j)-first z.1.2 u := by
  rw [rankAt,h.members hu hj]
  have eq := (occurrence h.stock hu (hj.trans_le (h.limit hu))).2
  change axis (positions z.1.2 (occur z u j) (first z.1.2 (owner (file z) (occur z u j)))) t = _
  rw [eq]
  interval_cases t <;> rfl

theorem Charted.original (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) :
    (name L u j).2.1 = (record (file z) (occur z u j)).2.2 := by
  rw [h.members hu hj]
  rfl

theorem Charted.ranks (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) :
    (name L u j).2.1 = pos y.1.2 (name L u j).1 := by
  have ht := (occurrence h.stock hu (hj.trans_le (h.limit hu))).1
  rw [h.original hu hj,h.label hu hj,Bins.row,h.labels.value _ ht]
  rfl

theorem Charted.place (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) (ht : t < 4) :
    rankAt L u j t < Short.extent L u ∧
    first z.1.2 u+rankAt L u j t = positionOf z.1.2 t (occur z u j) := by
  obtain ⟨lt,eq⟩ := occurrence h.stock hu (hj.trans_le (h.limit hu))
  obtain ⟨lo,hi⟩ := h.stock.ready.inside ht lt
  unfold file at eq
  rw [eq] at lo hi
  rw [h.local_rank hu hj ht,(h.positive hu (Nat.zero_le _ |>.trans_lt hj)).2.2]
  exact ⟨Nat.sub_lt_sub_right lo hi,Nat.add_sub_of_le lo⟩

theorem Charted.coordinate (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) (ht : t < 4) :
    key L u t j = Bins.coordinate (file z) z.1.2 t (first z.1.2 u+j) := by
  have low := (in_order (hj.trans_le (h.limit hu))).trans_le (h.stock.ready.bound hu)
  rw [key,h.offset hu,h.data.order.cell _ low,Option.getD_some]
  interval_cases t <;> rfl

theorem Charted.select (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) (ht : t < 4) :
    key L u t (rankAt L u j t) = valueAt L u j t := by
  obtain ⟨pos,eq⟩ := h.place hu hj ht
  have good := (occurrence h.stock hu (hj.trans_le (h.limit hu))).1
  rw [h.coordinate hu pos ht,eq,valueAt,h.original hu hj]
  exact h.stock.ready.value_at ht good

theorem Charted.bounded (h : Charted y z L b) (hu : u < owners (file z))
    (hj : j < Short.extent L u) (ht : t < 4) : key L u t j < y.2.1 := by
  obtain ⟨lt,_⟩ := h.stock.ready.entry ht hu (Nat.le_add_right _ _)
    (in_order (hj.trans_le (h.limit hu)))
  rw [h.coordinate hu hj ht]
  have eq : range z.1.1 = y.2.1 := by
    change range (file z) = _
    rw [range,h.labels.header]
    rfl
  exact (h.stock.good.values t ht _ lt).trans_eq eq

theorem Charted.sort (h : Charted y z L b) (hu : u < owners (file z))
    (ht : t < 4) (le : i ≤ j) (hj : j < Short.extent L u) :
    key L u t i ≤ key L u t j := by
  rw [h.coordinate hu (le.trans_lt hj) ht,h.coordinate hu hj ht]
  exact h.stock.ready.increasing ht hu (Nat.le_add_right _ _)
    (Nat.add_le_add_left le _) (in_order (hj.trans_le (h.limit hu)))

end GMP.Near.Short
