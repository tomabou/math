import NR15.Tier.FoldSurface
/-! The numerical input for one passage over the compressed history.
No theorem-only contact data from the cabinet are supplied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

abbrev Panel (F : Type) :=
  (Cabinet F × Grid F) × (Index × Extras) × Mem Ids × Mem ℕ × Mem ℕ

namespace Panel
variable {G : Type} (z : Panel F)

def cabinet := z.1.1
def contacts := z.1.2
def directory := z.2.1.1
def lists := z.2.1.2
def order := z.2.2.1
def peer := z.2.2.2.1
def serial := z.2.2.2.2

structure Ready (x : Cabinet F) (τ : Reprice.Task G n) (f : Fin m → G) : Prop where
  same : cabinet z = Uncut.thin x
  sound : Level.Sound n x
  sums : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)
  full : Full n x (contacts z)
  valid : Valid sound (directory z)
  more : More sound (lists z)
  packed : Packed sound (order z)
  peer : ∀ i : Fin n, ∃ j : Fin n, Panel.peer z i.val = j.val ∧ j ≠ i ∧ τ.name i = τ.name j
  serial : ∀ i : Fin n, ∃ j : Fin m, τ.name i = f j ∧ Panel.serial z i.val = j.val

end Panel
end NR15.Tier.Fold
