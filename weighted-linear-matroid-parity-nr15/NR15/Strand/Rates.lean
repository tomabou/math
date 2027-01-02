import NR15.Strand.Common

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

theorem mark_rate (n : ℕ) (P : Mouth.Scale) : Rated P (@Meter.mark n P) where
  light _ e := ite_eq_right (not_lt.mpr e)
  mono := by
    intro s t h
    have := Mouth.monotone (p:=P) h
    unfold Meter.mark
    split_ifs <;> omega

theorem factor_rate (n : ℕ) (P : Mouth.Scale) : Rated P (@Balance.factor n P) where
  light _ e := ite_eq_right (not_lt.mpr e)
  mono := fun _ _ h => Balance.unit_le (Mouth.monotone (p:=P) h) _


end NR15.Strand
