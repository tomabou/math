import NR15.Canvas.Grants
import NR53.TieLabMidDispatch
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

structure Grant (n : ℕ) (z : Cabinet F) (x : Tableau F) (N H D : ℕ) (T : ℝ) : Prop where
  read : ReaderReady n z (prior n z x).1 (prior n z x).2
  load : Restart.openTime (staging z x) ≤ T
  parts : Canvas.Allowance (operand n z x) 0 N H D (Roll.depth (Roll.layer z))
  bill : Canvas.bill N H 0 ≤ T

theorem Grant.one (v : Grant n y b k h d t) : 1 ≤ t :=
  (Restart.open_bounds _).1.trans v.load

variable (a : ∀ i, Grant (m i) (z i) (x i) (N i) (H i) (D i) (U i))
include a
theorem pay_thin : Paid F (fun i => (z i,x i)) (fun i =>
    ((prior (m i) (z i) (x i)).1,thin (operand (m i) (z i) (x i)))) U := by
  have p : Budget U := fun i => (a i).one
  have b := (fixed_staging.paid (fun i => (z i,x i)) p).seq
    ((Restart.paid_input (fun i => staging (z i) (x i)) (fun i => (a i).read.ready)).mono
      (fun i => (a i).load))
  apply (b.fst.snd.pair (b.thenFixed fixed_readThin p)).congr
  intro i
  rw [← (a i).read.width]
  rfl

theorem pay_pressed : Paid F (fun i => (z i,x i))
    (fun i => pressed (m i) (z i) (x i)) U := by
  let b := pay_thin a
  have e := b.snd.pair Paid.input.fst.snd
  have y := Canvas.paid (N:=N) (H:=H)
    (fun i => operand (m i) (z i) (x i)) (fun _ => [])
    (fun i => Canvas.open_input (a i).read.valid)
    (fun i => (z i).2) D (M:=fun i => Roll.depth (Roll.layer (z i)))
    (fun i => (a i).read.uses) (fun i => (a i).read.limit) (fun i => (a i).parts)
  exact b.fst.pair (e.seq (y.mono (fun i => (a i).bill)))


end NR15.Bar
