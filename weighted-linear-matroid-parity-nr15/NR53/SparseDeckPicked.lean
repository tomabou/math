import NR53.NeedleCheck
import NR53.NeedleLoop
import NR53.SparseKeysProgram

/-! A subsequence can contain additional idle cells at constant cost per tested entry. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s r t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online.Sweep
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}

def checkedCost (a : Track F) (δ : ℝ) (L : Finset ℕ) :=
  1 + ∑ j ∈ L, a.checked δ j

theorem checkedCost_one : 1 ≤ a.checkedCost δ L :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => zero_le_one.trans (checked_one ..))

end NR53.Phys.Uncut.Timeline.Track
