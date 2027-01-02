import NR15.Tier.WireGrid
/-! Local elimination for a single root component. The local
mandatory matrix is a principal block. Its columns have zero
boundary outside the block, which is enough for solvability. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Partial
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open GridOp
variable {F : Type} [Field F] [DecidableEq F]
variable {r h n a b m : ℕ} {M : Rects F}
  {d : Fin b ↪ Fin h} {f : Fin m ↪ Fin n}
  {D U : Mem ℕ}


structure Cover (M : Rects F) (d : Fin b ↪ Fin h) (f : Fin m ↪ Fin n) : Prop where
  regular : Regular (block h h M.1)
  slots : ∀ i, i ∉ Set.range d → ∀ j, M.1 i.val (d j).val = 0
  cols : ∀ i, i ∉ Set.range d → ∀ j, M.2.1 i.val (f j).val = 0

def crop (r s : ℕ) (d f : Mem ℕ) (X : Grid F) : Grid F :=
  rectangle r s (fun i j => X (d i) (f j))

def cut (a b m : ℕ) (D U : Mem ℕ) (M : Rects F) : Rects F :=
  (crop b b D D M.1,crop b m D U M.2.1,crop b m D U M.2.2.1,
    crop b b D D M.2.2.2.1,crop a m U U M.2.2.2.2)

def lists (d : Fin b ↪ Fin h) (D : Mem ℕ) := ∀ i, D i.val = (d i).val

theorem block_eq (c : lists d D) (p : lists f U) (X : Grid F) :
    block b m (crop b m D U X) = (block h n X).submatrix d f := by
  ext i j
  change crop _ _ _ _ _ i.val j.val = X _ _
  rw [crop,rectangle_in _ i.isLt j.isLt,c i,p j]

namespace Cover
variable (s : Cover M d f)
include s

theorem outside (i : Fin h) (p : i ∉ Set.range d) (y : Fin b → F) :
    (block h h M.1 *ᵥ embed d y) i = 0 := by
  change block h h M.1 i ⬝ᵥ embed d y = _
  rw [dot_embed]
  exact sum_eq_zero fun j _ => mul_eq_zero_of_left (s.slots i p j) _

theorem reg : Regular ((block h h M.1).submatrix d d) := by
  intro y q
  have g : embed d y = 0 := by
    apply s.regular
    funext i
    by_cases p : i ∈ Set.range d
    · obtain ⟨i,rfl⟩ := p
      change block h h M.1 (d i) ⬝ᵥ embed d y = _
      rw [dot_embed]
      exact congrFun q i
    exact s.outside i p y
  exact funext fun i => (embed_at d.injective y i).symm.trans (congrFun g (d i))

theorem solved_eq (a r : ℕ) (c : lists d D) (p : lists f U) (j : Fin m) :
    (solved r h n M).col (f j) =
      embed d ((solved a b m (cut a b m D U M)).col j) := by
  apply s.regular.inject
  rw [show block h h M.1 *ᵥ (solved r h n M).col (f j) =
    (block h n M.2.1).col (f j) from Normalize.solve h n _ _ s.regular _]
  have u := Normalize.solve b m (crop b b D D M.1) (crop b m D U M.2.1)
    (by rw [block_eq c c];exact s.reg) j
  rw [block_eq c c,block_eq c p] at u
  funext i
  by_cases w : i ∈ Set.range d
  · obtain ⟨i,rfl⟩ := w
    change _ = block h h M.1 (d i) ⬝ᵥ embed d _
    rw [dot_embed]
    exact (congrFun u i).symm
  rw [s.outside i w]
  exact s.cols i w j

end Cover
end NR15.Tier.Wire.Partial
