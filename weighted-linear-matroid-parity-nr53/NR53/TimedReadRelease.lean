import NR53.TimedReadCell
import NR53.NeedleOutput

/-! Full final materialization reads the very last board. Its cost is absorbed by the same sparse board estimate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Skew Skew.Hubs Front Front.Look Bands BranchOrder Alarm.Segments
open Alarm hiding range
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {p : Relay.Scan F}
variable {j i k l r c d : ℕ} {b : Bool}
variable {U₀ H₀ : Type} [Fintype U₀] {D₀ : Family F (Fin a.wide) U₀}
  {R₀ : Hubs D₀ H₀} {W₀ : H₀ → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}
open Alarm.Segments
open Alarm.Renumber
variable {x : Relay.Book} {y : Relay.Data} {q : Scanner F}
variable {π : Relay.Scan F} {γ : Device F} {J : Issuer F} {δ : ℝ}
variable {I : Type*} {A : I → Track F} {D S : I → ℕ} {T : I → ℝ}
open Held.Online.Flex SparseKeys
variable {n t m u : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
open Held.Online
open Alarm.Pilot (fetch)
variable {L : ℕ}
open Held.Online.Sweep

abbrev ExitPort (F : Type) := (ℕ × ℕ) × ℕ × BoardState F
abbrev ExitCode (F : Type) [Field F] [DecidableEq F] := Code F (ExitPort F) (Grid F)

theorem exit_limit (e : 0 < δ) (v : Selected J a) (h : a.Sparse (16*a.high)) :
    a.drain δ ≤ 1 + 2880*a.boardCost δ := by
  have m := (compact_budget e v (by omega : a.high ≤ 16*a.high) h).2
  apply m.trans
  have u := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (volume_linear v.toSound))
    (zero_le_one.trans (Windows.Pending.one_scale e.le v.fit.live))
  unfold meterFee boardCost
  push_cast at u
  refine add_le_add le_rfl ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 180)).trans_eq (by ring)

/-! Final materialization is charged to the same program budget and agrees cell by cell with the last logical matrix. -/
section
variable {X : Type} {D₁ : Query F X} {Z : X × F} {q₁ : ViewCode F}

theorem drain_scale (e : 0 < δ) (v : Selected J a) (h : a.Sparse (16*a.high)) :
    a.drain δ ≤ 2881*a.coreCost δ d := by
  have t := exit_limit e v h
  have l := (cost_floor (d:=d) v.toSound e).1
  have x : a.boardCost δ ≤ a.coreCost δ d :=
    le_add_of_nonneg_right (Nat.cast_nonneg _)
  linarith only [t,l,x]

end

end NR53.Phys.Uncut.Timeline.Track
