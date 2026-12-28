import GMP.Panels.SheetPayload
import GMP.Panels.SheetMask
import GMP.Panels.SheetRoots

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

noncomputable def atSlot : I ≃ Slots p.height := Equiv.ofBijective p.place reg.place_bij
noncomputable def atSource : R ≃ ↥p.spent := Equiv.ofBijective p.mark reg.mark_bij
noncomputable def toFrame : V I R ≃ Shell.Frame p.height p.spent :=
  Equiv.sumCongr reg.atSlot (Equiv.sumCongr reg.atSlot reg.atSource)

noncomputable def display : Shell.Display p.height (SignalSpace n m) :=
  fun j => (p.slot (reg.atSlot.symm j)).signal

theorem get (i : I) : reg.display (p.place i) = (p.slot i).signal := by
  change (p.slot (reg.atSlot.symm (reg.atSlot i))).signal = _
  rw [Equiv.symm_apply_apply]

theorem final : Shell.Terminal h.group h.last p.proposal reg.display := by
  intro j
  obtain ⟨i,rfl⟩ := reg.place_bij.2 j
  intro eq
  rw [reg.get]
  have last : (p.slot i).step = p.height (p.slot i).group := by
    change (p.slot i).step-1+1 = p.height (p.slot i).group at eq
    have := (p.slot i).live.2.1
    omega
  exact reg.signal last

omit [DecidableEq I] [Fintype R] [DecidableEq R] in
theorem cap (p : h.Sheet I R) (i : Slots p.height) : h.birth i.1 + i.2.val < 2*k+1 := by
  have bound := i.2.isLt
  have c := h.extent (p.height_present (Nat.zero_le _ |>.trans_lt bound))
  omega

theorem correspond (i : V I R) (c : h.Terminal) :
    h.plate (p.frame i) c = h.plate (h.fullName p.spent reg.display (reg.toFrame i)) c := by
  rcases i with i|(i|r)
  · exact h.input_vector _ _ _ _
  · change h.plate (p.slot i).output c =
      h.plate (some (inr (inl ((p.slot i).group,(p.slot i).step-1,reg.display (p.place i))))) c
    rw [reg.get]
    rfl
  rfl

end Regular

end Sheet
end GMP.Panels.FrozenChart
