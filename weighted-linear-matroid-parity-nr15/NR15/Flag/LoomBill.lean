import NR15.Flag.LoomCube

/-! The product charge is linear in the actual number of intervals.
The term involving both the output height and the stage count may
be paid by the scan that extracts the interval data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

variable {x : ι → X} {p q r : ι → ℕ} {A B : ι → Grid F}

theorem factor_mono (e : 0 < δ) (l : k ≤ d) : factor δ k ≤ factor δ d := by
  unfold factor
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ l) (by positivity)

theorem paid_multiply (e : 0 < δ)
    (tx : ∀ i, bill δ (p i) (q i) (r i) ≤ T i)
    (n : Paid F x p T) (m : Paid F x q T) (k : Paid F x r T)
    (a : Paid F x A T) (b : Paid F x B T) :
    Paid F x (fun i => Rect.multiply (A i) (B i) (p i) (r i) (q i)) T := by
  have h := cube_tiles e p q r
  let y := fun i => r i + 1
  have z : Paid F x y T := k.thenFixed (Fixed.var.inc (.num 1)) (h.budget.grow tx)
  exact (show Root.Bands.Tiles y p q r y y (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (cube δ ∘ r) T 1 δ from { h with total := fun i => (h.total i).trans (tx i) }).multiply
      z n z z k m a b

end NR15.Flag.Loom
