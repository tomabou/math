import GMP.Panels.VectorScope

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


theorem signal_scope (valid : B.Unused c₁) (nz : h.ordinarySignal c₁ x ≠ 0) :
    t.known x = true ∨ h.major x := by
  cases valid with
  | source z f =>
    obtain ⟨p,e,_,hit⟩ := h.signal_now nz
    cases e
    have eq : unitRow m (2*m+n) z = x := by
      change atom (unitRow m (2*m+n) z) x ≠ 0 at hit
      simpa [atom] using hit
    exact .inr (eq ▸ (show h.major (unitRow m (2*m+n) z) from trivial))
  | enter g j _ _ =>
    obtain ⟨p,e,_,hit⟩ := h.signal_now nz
    cases e
    change atom (h.first g) x ≠ 0 at hit
    obtain rfl : h.first g = x := by simpa [atom] using hit
    rcases g with J|p
    · exact .inl (h.pending (h.peak J)).1.1
    · exact .inr trivial
  | leave d b _ =>
    obtain ⟨p,e,_,hit⟩ := h.signal_now nz
    cases e
    have area := h.encoding_scope (b := b) (x := x) d.exit hit
    rcases g : d.group with J|p <;> rw [g,zoneOf] at area
    · exact .inl (h.member_known (h.peak J).1.1 area)
    · subst x; exact .inr trivial

theorem stencil_major (valid : B.Unused c₁) (nz : h.stencil c₁ x ≠ 0) : h.major x := by
  obtain ⟨_,e,hit⟩ := h.stencil_point nz
  exact h.glyph_major (B.signal_scope valid e) hit


end Bag
end GMP.Panels.FrozenChart

