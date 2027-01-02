import NR15.Bar.Process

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

open NR53.Phys.Bands
variable {m₀ : ℕ}

theorem allowance [NeZero n] (b₀ : ReadShape n d y b)
    (g : ReaderReady n y (prior n y b).1 (prior n y b).2)
    (q : Stature n (colors n b.1.2.1) (2*(p+1)) m₀ (slips y))
    (e : Reduce.Peel.Trace n (slips y) (prior n y b).2)
    (u : 10*n ≤ k) (h₀ : h*h ≤ k) (r : n+8*d+5 ≤ k) (r₀ : 8*d+5 ≤ h*h)
    (t₀ : 4*(2*(p+1))+5+m₀ ≤ h)
    (v : logFactor (Roll.depth (Roll.layer y)) ≤ 8*logFactor k) :
    Canvas.Allowance (operand n y b) 0 k h (4*(2*(p+1))+5+m₀)
      (Roll.depth (Roll.layer y)) := by
  have a : (operand n y b).2.width = n := rfl
  have a₁ : Finset.card (rowSet (operand n y b).2.width (operand n y b).1) = d := b₀.rows
  refine ⟨Pages.LocalPath.shallow (Canvas.open_input g.valid)
    (Stature.bounded (Stature.normalized q e)),?_,?_,t₀,h₀,g.count.trans u,v⟩
  · rw [a₁]; unfold Canvas.slots Canvas.runs;omega
  rw [a₁,a]; unfold Canvas.runs;omega


end NR15.Bar
