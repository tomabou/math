import NR15.Slope.Pin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}
  {Y U : Set (Fin n)} {j₁ : ℕ}

def under (a : Bank.Old F n) (χ : Fin n → Bool) (i : Fin n) :=
  dropPile (scheduled a.pile χ (χ (a.owner i)) (coins a i)) a.pile a.owner

variable (r₀ : Roots root a.owner χ a.price a.pile a.matrix M)
    (s₀ : Shows χ a z)
include s₀

theorem opened (i : Fin n) :
    Pencil.LoadedAt (openAt z i.val) (exposed r₀ i).child χ (exposed r₀ i).price
      (under a χ i) (fun j => coins a i j - (exposed r₀ i).hours j) := by
  rw [openAt,s₀.color]
  exact (s₀.load i).next r₀ _ 0

theorem flagged (i : Fin n) :
    Dawn.Mask (exposed r₀ i) (page z i.val).1 := by
  intro j
  unfold page
  dsimp only
  rw [s₀.color,s₀.width,tab_in _ _ j.isLt]
  exact (s₀.load i).flag_iff r₀ j _

theorem weights (i j : Fin n) :
    (fund z i.val).coeff (side z i.val) j.val = (exposed r₀ i).scalar j := by
  rw [s₀.color]
  exact (s₀.load i).coeff j _

theorem origin (i : Fin n) :
    AtRoot (exposed r₀ i) (page z i.val).2.2 := ⟨s₀.pin,s₀.price⟩

theorem mass (i : Fin n) :
    tally (scan p m f t z) (z.pin i.val) = weight p a i := by
  unfold tally scan
  dsimp only
  rw [s₀.width]
  exact total s₀.pin _ _

end NR15.Slope
