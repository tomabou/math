import GMP.Panels.Sheet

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

variable [Fintype R] [Fintype R'] [DecidableEq I] [DecidableEq R] [DecidableEq I'] [DecidableEq R']
  {U V' : Type} [Fintype U] [Fintype V'] [DecidableEq U] [DecidableEq V']
  {z : h.Sheet U V'}

theorem append (old : p.Regular h.plate) (next : q.Regular p.residual)
    (slots : Fintype.card I + Fintype.card I' = Fintype.card U)
    (roots : Fintype.card R + Fintype.card R' = Fintype.card V')
    (f : p.Covers z) (g : q.Covers z) :
    z.Regular h.plate ∧ z.residual = Residue.after p.residual q.frame := by
  have count : Fintype.card (V I R) + Fintype.card (V I' R') = Fintype.card (V U V') := by
    simp only [V,Fintype.card_sum]
    omega
  exact Residue.extend (I := V I R) (J := V I' R') (L := V U V')
    (A := h.plate) (u := p.frame) (v := q.frame) (x := z.frame)
    old next count f.frame g.frame

end Sheet
end GMP.Panels.FrozenChart

