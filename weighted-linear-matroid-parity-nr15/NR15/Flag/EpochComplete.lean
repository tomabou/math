import NR15.Flag.PierProgram
import NR15.Root.TFService

/-! # Dynamic flag program

The numerical program takes one initial pass, then handles arbitrary
valid changes and requests. The bound applies to all sufficiently large
logarithmic exponents. No internal state of a logical archive is required
from the caller. -/
noncomputable section
set_option autoImplicit false
namespace NR15.Flag.Aux.Epoch

variable (F : Type) [Field F] [DecidableEq F] {δ : ℝ}

theorem threshold (pos : 0 < δ) (c : ℕ) :
    ∃ j, ∀ k, j ≤ k → ∃ b : Kit F, b.k = k ∧ Program b δ c := by
  obtain ⟨j,h⟩ := Parameters.adequate pos c
  obtain ⟨J,ok⟩ := NR15.Root.TF.service (F:=F)
  exact ⟨j,fun k y => ⟨_,rfl,Machine.complete ok pos (h k y)⟩⟩

theorem program (pos : 0 < δ) (c : ℕ) : ∃ b : Kit F, Program b δ c := by
  obtain ⟨j,u⟩ := threshold F pos c
  obtain ⟨b,_,v⟩ := u j le_rfl
  exact ⟨b,v⟩

end NR15.Flag.Aux.Epoch
