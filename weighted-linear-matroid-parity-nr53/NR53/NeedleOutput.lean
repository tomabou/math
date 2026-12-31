import NR53.NeedleLoop
import NR53.UncutFinalGrid

/-! Evaluate the given compact stream up to the actual terminal matrix. This lemma charges all evaluations and the final materialization. It does not generate the stream. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s r t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online.Sweep

open Held.Online.Flex.Mass

theorem compact_budget (d : 0 < δ) (v : Selected J a) (b : a.high ≤ r) (e : a.Sparse r) :
    a.compactCost δ a.required ≤ 1+meterFee δ a.high a.cols a.window r ∧
    a.drain δ ≤ 1+meterFee δ a.high a.cols a.window r := by
  have p : a.compactCost δ a.required + a.drain δ ≤ 1+meterFee δ a.high a.cols a.window r := by
    rw [compactCost,add_assoc]
    exact add_le_add le_rfl (required_meter v d.le b e)
  exact ⟨(le_add_of_nonneg_right (zero_le_one.trans (v.drain_one d))).trans p,
    (le_add_of_nonneg_left (zero_le_one.trans compact_one)).trans p⟩

end NR53.Phys.Uncut.Timeline.Track
