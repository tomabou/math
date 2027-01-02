import NR15.Flag.LoomScan

/-! Payment for extracting all stages of one rectangular product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

theorem paid_marks (a : ι → Group F) :
    Paid F a (marks ∘ a) (scanCost ∘ a) := by
  let n := fun i => steps (a i).1
  let U := fun i => (2:ℝ)*width (a i)+1
  have u : Budget U := fun i => by unfold U;simp
  have b : Budget (scanCost ∘ a) := fun _ => scan_one _
  refine Paid.tabulate (n:=n) (f:=fun i => use (a i)) b u 1
    (fun i => ?_) (Fixed.var.fst.fst.snd.snd.paid a b)
    ((Fixed.bit false).paid a b) ?_
  · rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg _)
  exact paid_use (a:=fun j : Tick n => (a j.1,j.2.val)) (fun j => u _)
    (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_select (a : ι → Group F) :
    Paid F a (select ∘ a) (scanCost ∘ a) := by
  have b : Budget (scanCost ∘ a) := fun _ => scan_one _
  exact (Paid.input.pair (paid_marks a)).seq (Fixed.enumerate
    Fixed.var.fst.fst.fst.snd.snd (Fixed.var.fst.snd.get Fixed.var.snd) _ b
    (fun i => (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))))

def cost (δ : ℝ) (y : Group F) := scanCost y + bill δ (width y) (cols y.1) (inner y)

theorem part_scan (δ : ℝ) (y : Group F) : scanCost y ≤ cost δ y :=
  le_add_of_nonneg_right (by unfold bill factor; positivity)

theorem part_mul (δ : ℝ) (y : Group F) :
    bill δ (width y) (cols y.1) (select y).1 ≤ cost δ y := by
  rw [selected_size]
  exact le_add_of_nonneg_left (zero_le_one.trans (scan_one _))

theorem floor (δ : ℝ) (y : Group F) : 1 ≤ cost δ y :=
  (scan_one y).trans (part_scan δ y)

end NR15.Flag.Loom
