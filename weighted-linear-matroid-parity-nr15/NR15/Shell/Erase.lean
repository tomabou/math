import NR53.SparsePressFlight
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shell

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Phys.Uncut NR53.Postorder.Split
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {x : Refill.File F} {y : Package F} {v : Fast.Ranges}
  {i j k t h n l c m d : ℕ} {δ : ℝ}

def erase (x : Refill.File F) : Refill.File F :=
  ((x.1.1,fun _ _ _ => 0),x.2)

def skim (a : Refill.Cell F) : Refill.Cell F := (a.1,a.2.1,thinPile a.2.2)

theorem good (g : Fast.Good x v) : Fast.Good (erase x) v := ⟨g.1,g.2,g.3,g.4⟩

theorem write (x : Refill.File F) (i j : ℕ) (a : Refill.Cell F) :
    skim (x.write i j a) = (erase x).write i j (skim a) := by
  have f : (erase x).flags = x.flags := rfl
  have d : (erase x).data j = thinData (x.data j) := rfl
  simp only [Refill.File.write,f,d]
  split
  · simp only [skim,thin_add];rfl
  rfl

theorem cell (x : Refill.File F) (i j : ℕ) :
    skim (x.cell i j) = (erase x).cell i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change skim (x.write i j (x.cell i j)) = (erase x).write i j ((erase x).cell i j)
    rw [write,ih]

theorem line (x : Refill.File F) (i : ℕ) :
    skim (x.line i) = (erase x).line i := by
  by_cases h : i < x.width
  · rw [Refill.File.line,Refill.File.line,show (erase x).width = x.width from rfl,
      tab_in _ _ h,tab_in _ _ h]
    exact cell ..
  rw [Refill.File.line,Refill.File.line,show (erase x).width = x.width from rfl,
    tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  rfl


end NR15.Shell
