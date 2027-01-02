import NR53.ExpiryTreeProgram
import NR53.HeldStop
import NR53.UncutFinalGrid

/-! All expiration calculations, including changes in shortening status, take logarithmic time per changed pivot or stop. -/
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

/-! The initial time bank is empty and its remaining width is read from the actual launch. -/
section
open Held.Online.Flex SparseKeys
variable {n t m u : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass

abbrev Timing := PriorityTree.Board × ℕ × ℕ
abbrev Warm (F : Type) := StartResult F × Timing

/-! The event port contains only old state and sparse edits. The deadline is obtained from the priority tree before issuing the range clock. -/
abbrev Untimed (F : Type) := BoardInput F × Maps × Relay.Book × Segments.Stream × Segments.Stream
abbrev Notice (F : Type) := Untimed F × TimerInput
abbrev React (F : Type) := BoardState F × Relay.State
abbrev Response (F : Type) := React F × Timing

/-! A fixed composition runs the tournament and front programs once each, then advances the two scalar counters. -/
abbrev EventCode (F : Type) [Field F] [DecidableEq F] := Code F (Notice F) (Response F)

/-! The time for the priority tree and the scalar counter changes is absorbed in the former clock bound. -/
section
variable {v : StartCode F} {g : Forward F} {u₀ : BoardCode F} {R : ℕ → Relay.State}
  {s : TimerCode F} {b₀ : EventCode F} {P G C : ℕ}

theorem cost_floor (v : a.Sound) (g : 0 < δ) :
    (1:ℝ) ≤ a.coreCost δ d ∧ (a.clockArea:ℝ) ≤ a.coreCost δ d := by
  have e : 0 ≤ a.boardCost δ :=
    mul_nonneg (zero_le_one.trans (Windows.Pending.one_scale g.le v.fit.live)) (by positivity)
  have f : 0 < a.clockBuild d := by
    have := v.fit.cols
    have x : 0 < a.cols := by omega
    have l : 0 < a.high := by have := v.fit.rows;omega
    have := logFactor_pos a.cols
    unfold clockBuild;positivity
  have w : (1:ℝ) ≤ a.clockBuild d := by exact_mod_cast f
  unfold coreCost streamCost
  push_cast
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) a.clockArea],by linarith⟩

/-! No scalar deadline is supplied. Changed dates, interval orders and matrix edits suffice to return the next physical event and persist both clock states. -/

end

/-! At every intermediate position a scalar read of the pending frame agrees with the logical sequence of pivot additions. -/
section
open Held.Online Held.Online.Sweep
open Alarm.Pilot (fetch)
variable {L : ℕ}

abbrev ViewPort (F : Type) := Held.Frame F × ℕ × ℕ
abbrev ViewCode (F : Type) [Field F] [DecidableEq F] := Code F (ViewPort F) F

end

/-! One scalar read code serves all actual positions and adaptively chosen indices. No matrix is materialized by a probe. -/
section
open Held.Online
open Alarm.Pilot (fetch)
variable {L : ℕ}
open Held.Online.Sweep

abbrev Query (F X : Type) [Field F] [DecidableEq F] :=
  Code F (ℕ × X × F) (X × ℕ × ℕ)

variable {X : Type}

end

end

end NR53.Phys.Uncut.Timeline.Track
