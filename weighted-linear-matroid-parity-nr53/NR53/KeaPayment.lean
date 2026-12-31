import NR53.KeaRoom
import NR53.WhimbrelProgram
import NR53.RecoveryLabels

/-! Relate the live substitution to the identifiers of the returned child, without charging speculative unselected branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}
variable {W : Type} {J K : Type*} {T : J → ℝ}
open Branch
variable [DecidableEq F] {A B : Type} {L : Requests F A IDs J}
  {R' : Requests F B IDs J} {D : J → Grid F} {p w : J → ℕ}

def unitFee (s : ℝ) := Batch.load s * factor s

theorem unitFee_nn (a : 2 < s) : 0 ≤ unitFee s := by
  have a₀ : 0 ≤ factor s := (by norm_num : (0:ℝ) ≤ 136).trans (factor_low s)
  have a₁ : 1 ≤ Batch.load s := le_add_of_nonneg_right
    (mul_nonneg (zero_le_two.trans (Batch.factor_low a)) (by positivity))
  exact mul_nonneg (zero_le_one.trans a₁) a₀

def stake (s : ℝ) (N : ℕ) (k : ℕ) :=
  unitFee s * N * excess (s-1) k

def surcharge (F : Type) [Field F] (a : 2 < s) (p w : J → ℕ) :
    Batch.Extra J (Pool.Bundle F IDs) where
  value i _ y := stake s (w i) (chosen (p i) y.2.2).card
  nn _ _ _ := mul_nonneg (mul_nonneg (unitFee_nn a) (by positivity)) (excess_nn ..)

theorem child_reply (c : L.batch.Call) (r : L.live c) :
    (L.batch.localFn c.i c.j c.z).2 = L.received c := by
  simp only [Requests.live,needs,Bool.and_eq_true] at r
  change ((L.pool c.i).act L.emptyId (L.get c.i) c.j c.z).2 = _
  rw [act,ite_eq_left r.1,ite_eq_right (by simpa using r.2)]
  rfl

theorem actual_stake (a : 2 < s) (c : L.batch.Call) (r : L.live c) :
    (surcharge F a p w).leaf c = stake s (w c.i) (chosen (p c.i) (L.received c).2.2).card := by
  rw [Batch.Extra.leaf,child_reply c r]
  rfl

end NR53.Recovery.Upper
