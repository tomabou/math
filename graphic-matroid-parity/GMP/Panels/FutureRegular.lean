import GMP.Panels.FutureBoundary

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

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)


theorem regular : ∀ [Fintype (Combined B Q D)] [DecidableEq (Combined B Q D)],
    (h.plate.submatrix (together f) (together f)).det ≠ 0 := by
  have full :
      (h.plate.submatrix (h.formName D (display B Q)) (h.formName D (display B Q))).det ≠ 0 := by
    rw [h.form_selection (levels f)]
    exact f.reg.det (final f)
  have e := (Residue.relabel (v := together f) full (equal_size f) (cover f)).1
  have all := Shell.universal e
  exact fun u v => all u v

include f

theorem bound {ε : Bool} (stop : Sheet.Exhausted B ε) :
    (D \ B.spent).card ≤ 2*(B.closed ε).card := by
  have e := (permitted f ε).border stop (@regular n m k G s t a h Q D B f)
  change Fintype.card ↥(D \ B.spent) ≤ _ at e
  rw [Fintype.card_coe] at e
  exact e

end Forecast
end GMP.Panels.FrozenChart
