import GMP.Press.Opened
import GMP.Startup.Opening

/-! # A printer and the empty itinerary -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}

open GMP.Shell.Meta
variable {b cap fee : ℕ} {K : Kit W} {ℓ : Tracks.Ledger G}

open FrozenChart

theorem initial_day (cert : Shelf.Certified h ask c w v) (E₀ : h.Printer) (cap : ℕ)
    (K : Kit W) {z : Delta.Room W} (state : Delta.State h.emptyBag ε ask c z) :
    ∃ (T : h.Itinerary) (ℓ : Tracks.Ledger G),
      E₀.Daybook K ε ask c cap h.emptyBag T ℓ ∧ ℓ.time = 0 ∧
      E₀.online K ε ask c h.emptyBag T (blank n k K z) ∧
      ℓ.Present (wall k cap ε) (Tracks.span n) v := by
  obtain ⟨ℓ,time,tree,snap⟩ := cert.ledger (wall k cap ε)
  have now : ℓ.tree 0 = h.emptyBag.activeAt := tree.trans (Records.first_tree h).symm
  obtain ⟨T,flight⟩ := Itinerary.initial h ε now time
  have zero : h.emptyBag.days = 0 := rfl
  have ready : E₀.online K ε ask c h.emptyBag T (blank n k K z) := by
    refine ⟨⟨rfl,rfl,?_,?_⟩,rfl,⟨?_,?_⟩,state⟩
    · rw [zero,Nat.zero_mul]; rfl
    · intro j hj
      exact (Nat.not_lt_zero _ (zero ▸ hj)).elim
    · rw [zero,Nat.zero_mul]; rfl
    intro j d _ too
    rw [zero,Nat.zero_mul] at too
    exact (Nat.not_lt_zero _ too).elim
  exact ⟨T,ℓ,⟨flight,⟨_,ready⟩,⟨_,snap⟩,zero.trans_le (Nat.zero_le _)⟩,
    time,ready,snap⟩

end GMP.Press
