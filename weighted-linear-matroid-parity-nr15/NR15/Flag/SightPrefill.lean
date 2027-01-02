import NR15.Flag.SightTrayPay

/-! A table of initialized rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Sight
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



theorem paid_prefill {a : ι → Tray F} (b : Budget T)
    (w : ∀ i, ((a i).2.2.1.1:ℝ) * effort (a i) ≤ T i) :
    Paid F a (prefill ∘ a) T := by
  let U := fun i => (effort (a i):ℝ)
  let n := fun i => (a i).2.2.1.1
  have u : Budget U := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have f : Fixed F (fun z : Tray F => z.2.2.1.1) := by circuit
  have g : Fixed F (fun _ : Tray F => (fun _ : ℕ => (0:F))) := by circuit
  exact Paid.tabulate (n:=n)
    (f:=fun i k => beginAt (a i) k (size (a i).1.1)) b u 1 (by simpa using w)
    (f.paid a b) (g.paid a b)
    (paid_begin (fun _ => u _) (fun _ => le_rfl))

theorem paid_cut {a : ι → Wave.Bank F × ℕ} (b : Budget T)
    (w : ∀ i, ((a i).1.1:ℝ) ≤ T i ∧ ((a i).2:ℝ) ≤ T i ∧
      ((a i).1.1:ℝ)*(a i).2 ≤ T i) :
    Paid F a (fun i => cut (a i).1 (a i).2) T :=
  Fixed.payRect Fixed.var.fst.fst Fixed.var.snd
    (show Fixed F (fun z : ((Wave.Bank F × ℕ) × ℕ) × ℕ =>
      Patch.peek z.1.1.1.2 z.1.2 0 z.2) by circuit) a b w

end NR15.Flag.Ordered.Bottom.Pass.Sight
