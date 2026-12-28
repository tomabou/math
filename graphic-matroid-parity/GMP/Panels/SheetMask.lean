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

theorem input_vector (g : h.Group) (j : ℕ) (C : SignalSpace n m) (v : h.Terminal) :
    h.plate (h.inlet g j) v = h.plate (some (.inl (g,j-1,C))) v := by
  rcases v with _ | i | e | s <;> rfl

variable {H : h.Group → ℕ} {w : Shell.Display H (SignalSpace n m)}

def fullName (h : FrozenChart G s t k a) {H : h.Group → ℕ} (D : Finset (Fin n))
    (w : Shell.Display H (SignalSpace n m)) (i : Shell.Frame H D) : h.Terminal :=
  some (Shell.address D w i)

theorem full_age (i : Shell.Frame H D) :
    h.age (h.fullName D w i) = Shell.levels h.birth (2*k+1) H D i := by
  rcases i with i|(i|s) <;> rfl

theorem mask (cap : ∀ j : Slots H, h.birth j.1 + j.2.val < 2*k+1)
    (i j : Shell.Frame H D) :
    h.plate (h.fullName D w i) (h.fullName D w j) =
      Shell.selected h.rootTable D w i j := by
  rw [plate,Matrix.of_apply,h.full_age,h.full_age]
  split
  · rfl
  exact Eq.symm (of_not_not (mt (Shell.grade cap h.root_grade i j) ‹_›))
end GMP.Panels.FrozenChart

