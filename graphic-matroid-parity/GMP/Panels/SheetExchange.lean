import GMP.Panels.SheetDet
import GMP.Panels.SheetBridge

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

open UMP.Shell.Chain

namespace Sheet

variable {h} {I R I' R' : Type} [Fintype I] [Fintype I'] {p : h.Sheet I R} {q : h.Sheet I' R'}

variable [DecidableEq I] [Fintype R] [DecidableEq R]

namespace Regular

variable (reg : p.Regular h.plate)

open GMP.Certificate
open scoped symmDiff
include reg

theorem exchange (i : ℕ) (weight : Fintype.card I = i*(2*k+1))
    (amount : Fintype.card R = 2*i) :
    Exchange h.initial (s ∆ p.proposal) (h.roots \ p.spent) i (2*k+1) := by
  refine Shell.carry (I := h.Group) (E := Node n m → Bit) (B := h.rootTable)
    (Q := p.proposal) (h := p.height) (w := reg.display) (D := p.spent)
    h.root_contract i p.sub (reg.spent_card.trans amount) (reg.card.trans weight)
    reg.size reg.final ?_
  intro f d
  exact @selected n m k G s t a h I R _ p _ _ _ reg f d

end Regular

end Sheet
end GMP.Panels.FrozenChart
