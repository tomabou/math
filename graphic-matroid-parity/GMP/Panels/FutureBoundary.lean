import GMP.Panels.FutureCount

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

theorem Sheet.Regular.continueWith {h : FrozenChart G s t k a}
    {I R Y : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype Y] [DecidableEq Y] {p : h.Sheet I R}
    (old : p.Regular h.plate) (e : Y → h.Terminal)
    (reg : ∀ [Fintype (V I R ⊕ Y)] [DecidableEq (V I R ⊕ Y)],
      (h.plate.submatrix (Sum.elim p.frame e) (Sum.elim p.frame e)).det ≠ 0) :
    (p.residual.submatrix e e).det ≠ 0 :=
  (Residue.border (A := h.plate) (u := p.frame) old e e).symm.trans_ne reg

theorem Offers.Permitted.border {h : FrozenChart G s t k a}
    {B : h.Bag} {ε : Bool} {I R : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] {o : h.Offers I R}
    (p : o.Permitted B ε) (stop : Sheet.Exhausted B ε)
    (reg : ∀ [Fintype (V (Forecast.Prior B) (Forecast.Paid B) ⊕ V I R)]
      [DecidableEq (V (Forecast.Prior B) (Forecast.Paid B) ⊕ V I R)],
      (h.plate.submatrix (Sum.elim B.log.frame o.frame) (Sum.elim B.log.frame o.frame)).det ≠ 0) :
    Fintype.card R ≤ 2*(B.closed ε).card := by
  exact p.bound (B.reg.continueWith o.frame @reg) stop

end GMP.Panels.FrozenChart
