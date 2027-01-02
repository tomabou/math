import NR15.Shell.Erase

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shell

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Phys.Uncut NR53.Postorder.Split
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {x : Refill.File F} {y : Package F} {v : Fast.Ranges}
  {i j k t h n l c m d : ℕ} {δ : ℝ}

theorem heads (x : Refill.File F) : (erase x).heads = x.heads :=
  congrArg (tab 0 x.width) (show (fun i => ((erase x).line i).1) = fun i => (x.line i).1 from
    funext (fun i => (congrArg Prod.fst (line x i)).symm))

theorem fees (x : Refill.File F) : (erase x).fees = x.fees :=
  congrArg (tab 0 x.width) (show (fun i => ((erase x).line i).2.1) = fun i => (x.line i).2.1 from
    funext (fun i => (congrArg (fun a => a.2.1) (line x i)).symm))

theorem towers (x : Refill.File F) :
    (fun i => thinPile ((erase x).towers i)) = fun i => thinPile (x.towers i) := by
  funext i
  by_cases h : i < x.width
  · rw [Refill.File.towers,Refill.File.towers,show (erase x).width = x.width from rfl,
      tab_in _ _ h,tab_in _ _ h,← line]
    rfl
  rw [Refill.File.towers,Refill.File.towers,show (erase x).width = x.width from rfl,
    tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

def light (y : Package F) := (erase y.1,y.2)
theorem control (y : Package F) :
    reduced (convert (light y)) = reduced (convert y) := by
  change ((((((y.1.width,y.1.rows),(erase y.1).heads,(fun _ _ => (0:F)),y.2.2),
    (erase y.1).fees),y.2.1.2.2), fun i => thinPile ((erase y.1).towers i)),y.1.table,y.2.1) = _
  rw [heads,fees,towers]
  rfl


end NR15.Shell
