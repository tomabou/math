import NR53.NeedleIndices

/-! Run the supplied subsequence of commands, including the empty case. The cost includes the actual call charge for each visited cell. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s r t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online.Sweep

def compactCost (a : Track F) (δ : ℝ) (L : Finset ℕ) :=
  1 + ∑ j ∈ L, a.cell δ j

theorem compact_one : 1 ≤ a.compactCost δ L :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => zero_le_one.trans Held.Online.one_price)

end NR53.Phys.Uncut.Timeline.Track
