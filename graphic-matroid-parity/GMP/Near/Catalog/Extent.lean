import GMP.Near.Catalog.Ask

/-!
# Explicit physical threshold

The program uses a formula for the maximum size of a short list.
It needs no numerical constant obtained by an existence proof for
a running-time estimate.
-/

namespace GMP.Near.Catalog

open GMP.Queries.Digit GMP.Near.Partition GMP.Near.Aggregate GMP.Near.Bins

variable {k : ℕ} {f : Bool} {s : Source k} {r : Aggregate.Axes} {C : ℕ} {N : Network}

def extent (f : Bool) (s : Source k) := smallFactor f k*s.1.2.2.2

theorem physical (f : Bool) (h : Near.Ready s) :
    ∃ d, Near.Layout ((partitions f k).build s).1.1 s.2.2.size d (extent f s) := by
  obtain ⟨_,run⟩ := Partition.build_spec Bit f k
  obtain ⟨index,_⟩ := run s h
  have graph := index.toPhysicalGraph
  have layout := graph.layout
  rw [graph.data.bounds.2.2.2] at layout
  exact ⟨_,layout⟩

theorem threshold (m : Formed (partitions f k) C s r N)
    (h : Near.Ready s) (ok : Admissible s r) :
    ∃ d, Near.Layout N.g r.1.size d (extent f s) := by
  rw [ok.size,m.graph]
  exact physical f h

end GMP.Near.Catalog
