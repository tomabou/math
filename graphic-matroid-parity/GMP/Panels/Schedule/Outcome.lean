import GMP.Panels.FutureRestart
import GMP.Correctness

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


namespace Bag

variable {h} (B : h.Bag)


open scoped symmDiff

noncomputable def outcome (cap : ℕ) : GMP.Driver.Outcome m :=
  ⟨s ∆ B.proposal,⟨B.days,decide (B.days = cap)⟩⟩

theorem law {ε : Bool} {cap : ℕ} (hs : Lower G.matrix s (2*k+1))
    (bound : B.Bounded ε) (le : B.days ≤ cap)
    (done : B.days < cap → Sheet.Exhausted B ε) :
    GMP.Driver.TableLaw G.matrix (if ε then 1 else 2*k+1) cap k s (B.outcome cap) := by
  have below : decide (B.days = cap) = false → B.days < cap := by
    intro e
    exact le.lt_of_ne (of_decide_eq_false e)
  refine ⟨B.exchange.tight,fun e => of_decide_eq_true e,below,?_⟩
  intro eq j u next
  have cost := B.restart hs bound (done (below eq)) next
  change j ≤ B.days * _
  cases ε <;> simpa using cost

theorem limited : B.days ≤ n := by
  have lim := card_le_univ B.spent
  rw [B.cost,Fintype.card_fin] at lim
  omega

end Bag

end GMP.Panels.FrozenChart

