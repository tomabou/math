import NR15.Tier.SliceScatter
/-! A sparse rectangular scatter and its inverse, using each
written address once, independent of the size of the global grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Partial
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open GridOp NR15.Tier.Market
variable {F : Type} [Field F] [DecidableEq F]
variable {r h n b m : ℕ} {M : Rects F}
  {d : Fin b ↪ Fin h} {f : Fin m ↪ Fin n}
  {D U : Mem ℕ}


abbrev Ticket (F : Type) := (ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Grid F
variable {I : Type*} {T : I → ℝ} (x : I → Ticket F)
  (w : Budget T)
  (a : ∀ i, ((x i).1.1:ℝ) ≤ T i ∧ ((x i).1.2:ℝ) ≤ T i ∧ ((x i).1.1:ℝ)*(x i).1.2 ≤ T i)

include w a
theorem extract :
    Paid F x (fun i => crop (x i).1.1 (x i).1.2 (x i).2.1.1 (x i).2.1.2 (x i).2.2) T :=
  Fixed.payRect Fixed.left.fst Fixed.left.snd
    (show Fixed F (fun y : (Ticket F × ℕ) × ℕ =>
      y.1.1.2.2 (y.1.1.2.1.1 y.1.2) (y.1.1.2.1.2 y.2)) by circuit) _ w a

theorem deposit :
    Paid F x (fun i => spread (x i).1.1 (x i).1.2 (x i).2.1.1 (x i).2.1.2 (x i).2.2) T := by
  let y := Paid.input (F:=F) (a:=x) (T:=T)
  let n := fun i => (x i).1.1
  let u := fun i => ((x i).1.2:ℝ)+1
  have b : Budget u := fun _ => le_add_of_nonneg_left (by positivity)
  have p : Paid F x (fun i => tab (fun _ => 0) (n i)
      (fun j => row (x i).1.2 (x i).2.1.2 ((x i).2.2 j))) T := by
    refine Paid.tabulate w b 2 ?_ y.fst.fst ((Fixed.lit 0).empty.paid _ w) ?_
    · intro i
      unfold n u
      push_cast
      linarith [(a i).1,(a i).2.2]
    exact pay_plant (Fixed.lit 0) Fixed.left.fst.snd (.bit true)
      (show Fixed F (fun z : (Ticket F × ℕ) × ℕ => z.1.1.2.1.2 z.2) by circuit)
      (show Fixed F (fun z : (Ticket F × ℕ) × ℕ => z.1.1.2.2 z.1.2 z.2) by circuit)
      _ (fun _ => b _) (fun _ => le_add_of_nonneg_right zero_le_one)
  exact (y.pair p).seq (pay_plant (Fixed.lit 0).empty Fixed.left.fst.fst (.bit true)
    (show Fixed F (fun z : (Ticket F × Grid F) × ℕ => z.1.1.2.1.1 z.2) by circuit)
    (show Fixed F (fun z : (Ticket F × Grid F) × ℕ => z.1.2 z.2) by circuit)
    _ w (fun i => (a i).1))

end NR15.Tier.Wire.Partial
