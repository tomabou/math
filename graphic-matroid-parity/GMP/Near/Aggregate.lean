import GMP.Near.Aggregate.Build
import GMP.Near.Partitions

/-!
# Shared near graph and checked aggregate tests

The same method is used for construction and for every subsequent
query. Arithmetic costs of the numerical gate are included in
`Bins.Bounds.rebuild`. A small-list handler is supplied separately,
with its own potential and per-list price.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Near.Bins

variable {E : Type}

structure Constants where
  static : ℕ
  route : ℕ
  bins : Rates

structure Uniform (f : Bool) (k : ℕ) (a : Access E) (g : Gate E) (h : Constants) : Prop where
  method : Near.Correct f (partitions f k) h.static
  dispatch : ∀ z, (targetFormula.run z).2 ≤ h.route
  lists : Bins.Bounds a g h.bins

theorem uniform (f : Bool) (k : ℕ) (a : Access E) (g : Gate E) :
    ∃ h, Uniform f k a g h := by
  obtain ⟨C,method⟩ := partitions_correct f k
  obtain ⟨D,route⟩ := targetFormula.bounded
  obtain ⟨rates,bounds⟩ := ordinary_bound a g
  exact ⟨⟨C,D,rates⟩,method,route,bounds⟩

end GMP.Near.Aggregate
