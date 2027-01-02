import NR15.Canvas.Radical

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phys NR53.Phys.Bands Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Nested.Grove} {i j k n h t r l d c D m : ℕ} {s : ℝ}
  {x : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x.width)}

open NR53.Replace.Partial

theorem Size.control (z : Size w n h D) :
    effort w D + invoice w D (9/4+1/4) ≤ bill n h #w.live := by
  have a : (w.mass:ℝ) ≤ (h:ℝ)*h := by exact_mod_cast z.mass
  have b : (w.breadth:ℝ) ≤ n := Nat.cast_le.mpr z.breadth
  have ww : w.width ≤ n := by have := z.breadth; unfold Nested.Grove.breadth at this; omega
  have c : (h:ℝ)*h ≤ n := by exact_mod_cast z.cap
  have d := radical z.depth (show #w.live ≤ h*h by
    have := z.mass; unfold Nested.Grove.mass at this; omega)
  have q : (w.width:ℝ) * (D:ℝ)^2 ≤ (n:ℝ)*h^2 := by gcongr; exact z.depth
  have r : (w.width:ℝ)*D*(reach w D:ℝ) ≤ (n:ℝ)*h*(#w.live+2*h:ℝ) := by
    unfold reach
    push_cast
    have := z.depth
    gcongr
  let l := (logFactor n:ℝ)
  have u : (reach w D:ℝ)^((9/4+1/4:ℝ)-1) *
      (w.mass * ((logFactor w.width:ℝ)+1)) ≤ 4*h*(h+#w.live:ℝ)*(n*(l+1)) :=
    mul_le_mul d (mul_le_mul (a.trans c) (add_le_add_left
      (Nat.cast_le.mpr (logFactor_mono ww)) _) (by positivity) (by positivity))
      (by positivity) (by positivity)
  change w.overhead + w.width * (D:ℝ)^2 + (_ + _ + w.overhead + _) ≤ _
  refine le_trans (add_le_add (add_le_add z.area q)
    (add_le_add (add_le_add (add_le_add (mul_le_mul a b (by positivity) (by positivity)) u)
      z.area) r)) ?_
  unfold bill l
  rw [← sub_nonneg]; ring_nf; positivity

theorem pass (z : Size x.shape n h D) (b : #x.shape.live ≤ l) :
    passCharge (9/4+1/4) x D ≤ bill n h l :=
  z.control.trans (bill_mono le_rfl le_rfl b)


end NR15.Canvas
