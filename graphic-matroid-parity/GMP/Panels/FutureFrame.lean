import GMP.Panels.FutureOffers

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


variable {H : h.Group → ℕ} {u : Shell.Display H (SignalSpace n m)}

/-- Canonical zero inscription on the entrances. -/
def formName (_h : FrozenChart G s t k a) {H : _h.Group → ℕ} (D : Finset (Fin n))
    (u : Shell.Display H (SignalSpace n m)) : Shell.Frame H D → _h.Terminal
  | inl i => _h.inlet i.1 (i.2.val+1)
  | inr (inl i) => _h.outlet i.1 (i.2.val+1) (u i)
  | inr (inr z) => _h.supply z.val

theorem form_contact (i : Shell.Frame H D) (x : h.Terminal) :
    h.plate (h.formName D u i) x = h.plate (h.fullName D u i) x := by
  rcases i with i|(i|z)
  · exact h.input_vector _ _ _ _
  · rfl
  rfl

theorem form_selection (cap : ∀ j : Slots H, h.birth j.1 + j.2.val < 2*k+1) :
    h.plate.submatrix (h.formName D u) (h.formName D u) =
      Shell.selected h.rootTable D u := by
  ext i j
  rw [Matrix.submatrix_apply,h.form_contact,h.swap_contact,h.form_contact,h.swap_contact]
  exact h.mask cap _ _

end GMP.Panels.FrozenChart

