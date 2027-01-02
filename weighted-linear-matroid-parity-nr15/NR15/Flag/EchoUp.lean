import NR15.Flag.EchoFixed

/-! The two physical arrays and the script results suffice
to assemble the final grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Echo
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



open Sight
variable {δ : ℝ} {u : Bool}

abbrev Finish (F : Type) := Back F × Mem ℕ × Grid F
theorem paid_up {a : ι → Back F} (pos : 0 < δ) (fits : ∀ i, Fits δ (a i) (T i)) :
    Paid F a (up ∘ a) T := by
  have b := budget fits
  have x := Paid.input (F:=F) (T:=T) (a:=a)
  have y := (paid_request fits).seq ((Patch.paid pos).paid (fun i => (fits i).2.2.2.2.2))
  have p : Fixed F (log (F:=F)) := by unfold log; circuit
  let U := fun i => ((a i).1.1.1:ℝ)+1
  have u : Budget U := fun _ => le_add_of_nonneg_left (by positivity)
  have m := (p.paid a b).seq (paid_modes b u (fun i => (fits i).1)
    (fun i j l => (Nat.cast_le.mpr ((fits i).2.1 j l)).trans
      (le_add_of_nonneg_right zero_le_one)))
  have d : Fixed F (fun z : Finish F => D z.1.1.1) := by circuit
  have w : Fixed F (fun z : Finish F => W z.1.1.1) := by circuit
  have f : Fixed F (fun z : (Finish F × ℕ) × ℕ =>
    combine (z.1.1.2.1 z.2) (z.1.1.1.2.2 z.1.2 z.2)
      (z.1.1.1.1.2.2 z.1.2 z.2) (z.1.1.2.2 z.1.2)) := by circuit
  exact (x.pair (m.pair y)).seq
    (d.payRect w f _ b (fun i => area_covers (fits i).2.2.1))

end NR15.Flag.Ordered.Bottom.Pass.Echo
