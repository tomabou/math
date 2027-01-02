import NR15.Flag.DyadLife

/-! One span selection costs at most twice the width of the span,
including at the end of the horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


variable {z : ι → Probe}

theorem paid_checked (b : Budget T) (u : ∀ i, ((z i).2.1.1:ℝ) ≤ T i) :
    Paid F z (checked ∘ z) T := by
  let f := fun y : (Probe × ℕ) × Bool =>
    let t := y.1.1.2.1.1*y.1.1.2.1.2 + y.1.2
    y.2 && decide (t < y.1.1.1.1) && y.1.1.1.2 t y.1.1.2.2
  exact Fixed.var.snd.fst.fst.payScan (Fixed.bit true)
    (show Fixed F f by unfold f; circuit) z b u

theorem paid_selected (b : Budget T) (u : ∀ i, (2:ℝ)*(z i).2.1.1 ≤ T i) :
    Paid F z (selected ∘ z) T := by
  let p := fun y : Probe => (y.1,larger y.2.1,y.2.2)
  have v : Paid F z (p ∘ z) T := (show Fixed F p by unfold p; circuit).paid z b
  have h : ∀ i, (((p ∘ z) i).2.1.1:ℝ) ≤ T i := by
    intro i; simpa [p,larger] using u i
  have q := paid_checked (F:=F) (z:=z) b (fun i => by linarith [u i,Nat.cast_nonneg (α:=ℝ) (z i).2.1.1])
  exact (q.pair (v.seq (paid_checked b h))).thenFixed
    (show Fixed F (fun y : Bool × Bool => y.1 && !y.2) by circuit) b

end NR15.Flag.Dyad
