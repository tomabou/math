import NR53.Rebuild

/-! W.3. Normal form for the next dual action.
This is the mathematical phase relation, independent of its implementation. -/
set_option autoImplicit false
namespace NR53.Snapshot
open Finset Locations
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {X Y Z : Snapshot r p e} {b : Counts}

structure Prepared (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) : Prop where
  valid : X.valid A c
  coherent : Coherent X.dual X.live
  nested : X.dual.Nested
  enough : X.dual.live.card+1 ≤ X.vertices

structure Ready (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) : Prop
    extends Prepared A c X where
  exactCount : X.vertices = X.dual.live.card+1
  simple : X.dual.Simple X.live
  exhausted : Exhausted A (markedCost c X.marks) X.dual X.chosen X.live

def todo (X : Snapshot r p e) : ℕ := X.vertices + X.live.card

theorem Ready.recover (h : Ready A c X) {K : Selection p} (full : Completed A K ∅)
    (pos : 0 < X.live.card) :
    ∃ G : Locations r e (X.dual.live.card+1),
      G.Fits X.dual ∧ G.Paths X.dual ∧ (G.nodes X.live).Reduced X.live.card := by
  have t := h.valid.basis.2
  have a := full.2
  rw [card_empty] at a
  exact Hierarchy.rebuild h.nested h.valid.odd h.simple (by omega) pos

end NR53.Snapshot
