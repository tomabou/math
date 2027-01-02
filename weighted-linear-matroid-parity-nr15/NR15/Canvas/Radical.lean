import NR15.Canvas.Survey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phys NR53.Phys.Bands Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Nested.Grove} {i j k n h t r l d c D m : ℕ} {s : ℝ}
  {x : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x.width)}

theorem radical (a : D ≤ h) (b : l ≤ h*h) :
    ((l+2*D:ℕ):ℝ)^((9/4+1/4:ℝ)-1) ≤ 4*(h:ℝ)*(h+l:ℝ) := by
  let v : ℝ := (l+2*D:ℕ)
  have w : l + 2*D ≤ (2*h)^2 := by
    rcases h.eq_zero_or_pos with z|z
    · subst h; simp at a b; simp [a,b]
    nlinarith [Nat.mul_le_mul_left h z]
  have t : Real.sqrt v ≤ 2*h := Real.sqrt_le_iff.mpr ⟨by positivity,by unfold v; exact_mod_cast w⟩
  have f : v ≤ 2*(h+l:ℝ) := by unfold v; exact_mod_cast (by omega : l + 2*D ≤ 2*(h+l))
  have m : v^((9/4+1/4:ℝ)-1) = v * Real.sqrt v := by
    have y : 0 ≤ v := Nat.cast_nonneg _
    rw [show (9/4+1/4:ℝ)-1 = 1+(1/2) by norm_num,Real.sqrt_eq_rpow]
    rcases y.eq_or_lt with q|q
    · rw [← q,Real.zero_rpow (by norm_num : (1+(1:ℝ)/2) ≠ 0),zero_mul]
    rw [Real.rpow_add q,Real.rpow_one]
  rw [m]
  exact (mul_le_mul f t (Real.sqrt_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

structure Size (w : Nested.Grove) (n h D : ℕ) : Prop where
  mass : w.mass ≤ h*h
  breadth : w.breadth ≤ n
  depth : D ≤ h
  cap : h*h ≤ n

theorem Size.area (z : Size w n h D) :
    w.overhead ≤ (h:ℝ)*h*n := by
  have a := z.mass
  have b := z.breadth
  unfold Nested.Grove.mass at a
  unfold Nested.Grove.breadth at b
  rw [Nested.Grove.overhead]
  exact_mod_cast Nat.mul_le_mul (show w.count+1 ≤ h*h by omega) (show w.width+w.count+1 ≤ n by omega)


end NR15.Canvas
