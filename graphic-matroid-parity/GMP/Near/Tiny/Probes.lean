import GMP.Near.Tiny.Equivalent

/-!
# The value returned by a representative on every actual occurrence
-/

namespace GMP.Near.Tiny

variable {x : Slots} {q : Packet} {k i l : ℕ} {y : Bins.Feed} {z : Bins.Depot}
    {U : Short.Menu}

theorem Known.equivalent (h : Known k y z x) (w : Compressed k x q.2.1)
    (p : Positions x.1.1 x.1.2.1.1.2 x.2 q.1) (hi : i < Short.extent x.1.2.1.1.2 x.2)
    (o : Short.Ordered U z x.1.2.2) (le : U.width ≤ x.1.1.2) :
    U.Equal (Short.representative z x.2) (synthetic k x (label (x.1.1,q,i)))
      (Short.name x.1.2.1.1.2 x.2 i).2.1 := by
  obtain ⟨lt,eq⟩ := Short.occurrence h.chart.stock h.owner (hi.trans_le (h.chart.limit h.owner))
  intro j hj
  have e := o.exact lt hj
  dsimp only at e ⊢
  rw [eq] at e
  rw [← e]
  exact h.compare w p hi (hj.trans_le le)
    (o.table.correct.2 _ j (hj.trans_eq o.table.width.symm)) rfl

theorem Known.probe (h : Known k y z x) (w : Compressed k x q.2.1)
    (p : Positions x.1.1 x.1.2.1.1.2 x.2 q.1) (hi : i < Short.extent x.1.2.1.1.2 x.2)
    (o : Short.Ordered U z x.1.2.2) (le : U.width ≤ x.1.1.2) (hl : l < U.copies) :
    U.positive l (Short.name x.1.2.1.1.2 x.2 0).1 (synthetic k x (label (x.1.1,q,i))) ↔
      U.positive l (Short.name x.1.2.1.1.2 x.2 i).1 (Short.name x.1.2.1.1.2 x.2 i).2.1 := by
  obtain ⟨lt,eq⟩ := Short.occurrence h.chart.stock h.owner (hi.trans_le (h.chart.limit h.owner))
  have r := h.equivalent w p hi o le
  rw [h.chart.original h.owner hi] at r
  rw [h.chart.first h.owner ((Nat.zero_le _).trans_lt hi),h.chart.label h.owner hi,
    h.chart.original h.owner hi]
  have c := o.coherent _ lt _ hl (synthetic k x (label (x.1.1,q,i)))
  dsimp only at c
  rw [eq] at c
  exact c r

end GMP.Near.Tiny
