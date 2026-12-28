import GMP.Panels.SheetExposed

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

theorem unseen (gap : p.height g + 1 < j) (u : V I R) :
    h.plate (h.inlet g j) (p.frame u) = 0 := by
  by_contra nz
  obtain ⟨C,eq⟩ := h.input_link (by omega) nz
  rcases u with i | (i|z)
  · cases eq
  · change (p.slot i).output = _ at eq
    simp only [Draft.output,outlet,Option.some.injEq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at eq
    have high := p.height_at i
    rw [eq.1] at high
    have lo := (p.slot i).live.2.1
    omega
  cases eq

variable [DecidableEq I] [Fintype R] [DecidableEq R]

theorem unchanged (gap : p.height g + 1 < j) (x : h.Terminal) :
    p.residual (h.inlet g j) x = h.plate (h.inlet g j) x :=
  Residue.unused (I := V I R) (u := p.frame) (unseen gap) x

theorem unchanged_zero (gap : p.height g < j) (x : h.Terminal) :
    p.residual (h.outlet g j 0) x = h.plate (h.outlet g j 0) x :=
  Residue.unused (I := V I R) (u := p.frame)
    (fun i => (h.swap_contact _ _).trans (empty_above (by omega) gap.le i)) x

end Sheet
end GMP.Panels.FrozenChart

