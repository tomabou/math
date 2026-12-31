import NR53.KeaRoom
import NR53.FirecrestFetch

/-! The shortest search is evaluated at its full, uncompressed dimensions. The logarithm does not depend on the weights. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}
variable {x : Deck} {W : Type} {J K : Type*} {T : J → ℝ}
  {R : J → Deck.Feed F W}

theorem full_bill {x : Force.Heavy F}
    (r : x.fullRows ≤ 8*m) (t : x.fullWidth ≤ 10*N) :
    (x.fullRate:ℝ) ≤ 6480*area m N := by
  have a := Nat.mul_le_mul_left 81 (Nat.mul_le_mul r t)
  have b : 64*x.fullWidth ≤ 640*N := by omega
  have l : x.fullRate ≤ 6480*(m*N*logFactor (640*N)) :=
    (Nat.mul_le_mul a (logFactor_mono b)).trans_eq (by ring)
  unfold area
  exact_mod_cast l

theorem selection_cost [DecidableEq F] {x : Book.Argument F}
    (j : 0 < m) (t : m ≤ N)
    (r : (Book.heavy x).fullRows ≤ 8*m) (z : (Book.heavy x).fullWidth ≤ 10*N)
    (l : Book.size x ≤ N) (b : (Book.sheet x).1 ≤ N+2) :
    Book.shortBill x ≤ 6500*area m N := by
  have g : Book.size x+(Book.sheet x).1 ≤ 4*(m*N) := by
    have := Nat.le_mul_of_pos_left N j
    omega
  have y : ((Book.size x+(Book.sheet x).1:ℕ):ℝ) ≤ 4*((m:ℝ)*N) := by exact_mod_cast g
  unfold Book.shortBill
  linarith only [full_bill r z,cells m N,y,show 0 ≤ (m:ℝ)*N by positivity]

end NR53.Recovery.Upper
