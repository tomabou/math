import NR15.Bar.Entry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
open NR53.Contacts.Remap NR53.Phys.Reader.Collect.Balance
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}
  {k n h d p : ℕ} {y : Cabinet F} {b : Tableau F} {t : ℝ}

def charge (N h k : ℕ) := 100000*N*(h*h+k+1)*(logFactor N+1)^2

variable {w c T : ℕ}

theorem allowance_num (l : n+4 ≤ w) (a : 8*d+5 ≤ h*h)
    (v : c ≤ 165*(k+1)*w*logFactor w) (b : logFactor T ≤ 8*logFactor w) :
    (n+12*(n*(2*d+2)+2*c)+4)*(logFactor n+logFactor T) + c + (d+1)*(n+1)
      ≤ charge w h k := by
  let y := w*(h*h+k+1)*(logFactor w+1)
  have z : w*(h*h+k+1) ≤ y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have s : w ≤ y := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans z
  have t : n*(2*d+2) ≤ y :=
    (Nat.mul_le_mul (by omega) (by omega)).trans z
  have c₀ : c ≤ 165*y := by
    apply v.trans
    rw [show 165*(k+1)*w*logFactor w = 165*(w*(k+1)*logFactor w) by ring]
    unfold y;gcongr <;> omega
  have f : (d+1)*(n+1) ≤ y := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul (by omega) (by omega)).trans z
  have q := logFactor_mono (show n ≤ w by omega)
  have e := Nat.mul_le_mul
    (show n+12*(n*(2*d+2)+2*c)+4 ≤ 4000*y by omega)
    (show logFactor n+logFactor T ≤ 9*(logFactor w+1) by omega)
  have m : y ≤ y*(logFactor w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [show 4000*y*(9*(logFactor w+1)) = 36000*(y*(logFactor w+1)) by ring] at e
  rw [show charge w h k = 100000*(y*(logFactor w+1)) by unfold charge y;ring]
  omega

theorem opening (l : n+4 ≤ w) (a : 8*d+5 ≤ h*h)
    (v : c ≤ 165*(k+1)*w*logFactor w) (b : logFactor T ≤ 8*logFactor w) :
    Restart.openingLimit n d c T ≤ (charge w h k : ℝ) := by
  unfold Restart.openingLimit Restart.readLimit Reduce.line
  exact_mod_cast allowance_num l a v b


end NR15.Bar
