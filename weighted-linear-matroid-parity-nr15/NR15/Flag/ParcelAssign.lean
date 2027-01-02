import NR15.Flag.ParcelFee

/-! Uniform implementation of the two sparse writes and of
the sorted pale schedule for a single slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

abbrev TickAt (F : Type) := (Root F × ℕ) × Layout
theorem paid_assign {a : ι → TickAt F}
    (b : Budget T)
    (w : ∀ i, Merge.price (Fold.fringe (lists (a i).1.1.1 (a i).1.2)).1 ≤ T i)
    (v : ∀ i, ((Fold.light (lists (a i).1.1.1 (a i).1.2)).1:ℝ) ≤ T i)
    (p : ∀ i, (extra (a i).1.1.1 (a i).1.2:ℝ) ≤ T i) :
    Paid F a (fun i => assign (a i).1.1 (a i).1.2 (a i).2) T := by
  have c : Fixed F (fun z : TickAt F => core z.1.1.1 z.1.2) := by unfold core; circuit
  have d := (c.paid a b).seq (Pale.Layout.paid.mono w)
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have y : Fixed F (fun z : TickAt F × Ids =>
      (z.1.2.1.1 + 3*z.2.1,store z.1.2.1.2 z.1.1.2 (z.2,z.1.2.1.1))) := by circuit
  have g := pay_scatter (a:=a)
    (show Fixed F (fun z : TickAt F => (Fold.light (lists z.1.1.1 z.1.2)).1) by circuit)
    (show Fixed F (fun z : TickAt F × ℕ =>
      (Fold.light (lists z.1.1.1.1 z.1.1.2)).2 z.2) by circuit)
    Fixed.var.fst.fst.snd Fixed.var.snd.snd.fst b v
  have h := (x.pair d).seq (pay_scatter
    (show Fixed F (fun z : TickAt F × Ids => 3*z.2.1) by circuit)
    (show Fixed F (fun z : (TickAt F × Ids) × ℕ => z.1.1.2.1.1 + z.2) by circuit)
    Fixed.var.fst.fst.fst.snd Fixed.var.fst.snd.snd.snd b p)
  exact ((x.pair d).thenFixed y b).pair (g.pair h)

end NR15.Flag.Ordered.Bottom.Pass.Parcel
