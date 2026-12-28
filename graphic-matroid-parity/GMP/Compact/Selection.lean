import GMP.Compact.Measured

/-!
# When a reduced computation is independent of the continuation

A graph with no usable labels needs no solver call at all. Otherwise
we observe the four stopping tests on the retained graph. A success
fixes both the mask and the complete inner event sequence.
-/

namespace GMP.Compact

open Execution Reduction.ArrayCode

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def Ready : Prop :=
  0 < G.retained.card →
    ∃ y, (Shortcut.probe (Shortcut.tests L) (GMP.encode G.pack.reduced)).1 = .inl y

theorem ready_small (short : G.retained.card ≤ L) : Ready L G := by
  intro _
  obtain ⟨z,hit,_⟩ := Shortcut.small L G.pack.reduced short
  exact ⟨z.1,congrArg Prod.fst hit⟩

def innerLog := Shortcut.probe (Shortcut.tests L) (GMP.encode G.pack.reduced)

def insideCost := if G.retained.card = 0 then 0 else (innerLog L G).2.length

theorem insideCost_le : insideCost L G ≤
    Shortcut.limit L G.active.card G.retained.card := by
  unfold insideCost
  split
  · exact Nat.zero_le _
  exact Shortcut.price L G.pack.reduced

end GMP.Compact
