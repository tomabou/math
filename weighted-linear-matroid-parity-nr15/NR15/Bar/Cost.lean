import NR15.Bar.Limit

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

variable {w c T : ℕ}

theorem costs (n h k : ℕ) : Canvas.bill n h 0 ≤ (charge n h k : ℝ) := by
  unfold Canvas.bill
  simp only [Nat.cast_zero,add_zero]
  suffices a : 200*n*h*h*(logFactor n+1) ≤ charge n h k by exact_mod_cast a
  rw [show 200*n*h*h = 200*n*(h*h) by ring,charge]
  gcongr
  · decide
  · omega
  · exact Nat.le_self_pow (by decide) _

theorem charged (n h k : ℕ) : n ≤ charge n h k := by
  unfold charge
  exact (Nat.le_mul_of_pos_left n (by decide : 0 < 100000)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem stripe (v : 10*n+1 ≤ w) (a : 8*d+5 ≤ h*h) :
    Restart.translation n (10*n) (6*d+2) ≤ (charge w h k : ℝ) := by
  unfold Restart.translation
  suffices t : (6*d+2+1)*((n+1)*logFactor (10*n)) + (6*d+2+1)*(n+10*n+1)
      ≤ charge w h k by exact_mod_cast t
  have s := logFactor_mono (show 10*n ≤ w by omega)
  have f : (6*d+2+1)*((n+1)*logFactor (10*n)) ≤
      (h*h+k+1)*(w*(logFactor w+1)^2) := by
    have y := Nat.le_self_pow (by decide : 2 ≠ 0) (logFactor w+1)
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have t : (6*d+2+1)*(n+10*n+1) ≤ (h*h+k+1)*(2*w*(logFactor w+1)^2) :=
    Nat.mul_le_mul (by omega)
      (le_trans (by omega : n+10*n+1 ≤ 2*w) (Nat.le_mul_of_pos_right _ (by positivity)))
  refine (Nat.add_le_add f t).trans ?_
  rw [charge]
  ring_nf
  omega

theorem price [NeZero n] (a : ReadShape n d y b)
    (g : ReaderReady n y (prior n y b).1 (prior n y b).2)
    (v : 10*n+1 ≤ w) (t : 8*d+5 ≤ h*h) :
    mapPrice n y b ≤ (charge w h k : ℝ) := by
  let u := pressed n y b
  have c : (Observed.layout n u.2.1).count ≤ 10*n := g.count
  have l : u.2.2.1.1 ≤ 4*(Bands.rowSet n b.1.2.1).card+2 := g.valid.result.2
  rw [a.rows] at l
  exact le_trans (Restart.translate_mono (n:=n) le_rfl c (by omega : u.2.2.1.1 ≤ 6*d+2))
    (stripe v t)


end NR15.Bar
