import NR15.Root.MeasurePad
import NR15.Root.BeginSize

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Measure
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {s r a d L b ℓ : ℕ} {u v C : ℝ}
open NR15.Root.Board (Phase.budget)

structure Good (N R g : ℕ) (ε : ℝ) : Prop extends Mileage.Scale N R g ε where
  large : 2^20 ≤ R
  small : ε ≤ 1
variable (h : Good N R g ε)

theorem trials_above : g ≤ trials N R g := by
  unfold trials
  split
  · exact le_rfl
  exact Nat.le_mul_of_pos_right _ (pad_pos _)

theorem trials_below : trials N R g ≤ g*pad N := by
  unfold trials
  split
  · exact Nat.le_mul_of_pos_right _ (pad_pos _)
  exact le_rfl

include h
theorem Good.early : trials N R g ^ 5 < dark N R ↔ g ^ 5 < R := by
  have p := pad_pos N
  unfold trials dark
  split
  next x =>
    exact iff_of_true (x.trans_le (Nat.le_mul_of_pos_right _ p)) x
  next x =>
    have l := Nat.mul_le_mul (not_lt.mp x) (Nat.le_self_pow (by decide : 5 ≠ 0) (pad N))
    rw [← mul_pow] at l
    exact iff_of_false l.not_gt x

theorem Good.basis : Fare.Basis (up N) (dark N R) R g (trials N R g) (pad N) ε := by
  have p := pad_large N
  have a := h.large
  refine ⟨a,h.rounds,trials_above,trials_below.trans (Nat.mul_le_mul_right _ h.cap),
    ?_,Nat.mul_le_mul_right _ h.room,h.early,?_,high h.room,h.slack⟩
  · exact le_trans (by omega : R+1 ≤ R*64) (Nat.mul_le_mul_left _ p)
  intro w
  have x := (Nat.pow_le_pow_right h.rounds (by decide : 5 ≤ 8)).trans_lt w
  rw [trials,ite_eq_left x]
  exact w.le.trans (Nat.le_mul_of_pos_right _ (pad_pos _))

theorem Good.scale : Mileage.Scale (up N) R g ε :=
  ⟨h.ample,h.room.trans (up_le _),h.rounds,h.cap,h.slack⟩

theorem Good.space (l : n ≤ N) : Board.Begin.Space n (up N) (dark N R) R (pad N) := by
  refine ⟨?_,Nat.mul_le_mul_right _ l,le_rfl⟩
  have := logFactor_pos n
  have := logFactor_mono l
  unfold pad
  omega

end NR15.Root.Measure
