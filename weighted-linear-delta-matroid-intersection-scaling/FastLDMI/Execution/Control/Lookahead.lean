import FastLDMI.Execution.Control.Growth
import FastLDMI.Numeric.Dynamic.MarginFrame
import FastLDMI.Numeric.Dynamic.Setup

/-! All look-ahead controls at a valid level. The bound uses the public dimension and the program's fixed degree only. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

theorem growth_safe {s p q ρ : ℕ}
    (c : Config n M u R D ρ) (r : R = 300*Scaling.bits n) (sq : M^2 ≤ 4*n)
    (lev : Level R D L i s p) (hp : p ≤ n) (hq : q ≤ n) (fits : stretch R ρ * L ≤ M) :
    let b := (600*n)^D*n
    Safe b firstCode L ∧ Safe b stepCode (R,s) ∧ Safe b (testCode D) (R,p,q) := by
  let b := (600*n)^D*n
  have pos := c.pos
  have r₀ := c.ratio
  have d := c.degree
  have r₁ : R ≤ 600*n := by have := Scaling.bits_le c.pos;omega
  have a : 600*n ≤ b := (Nat.le_self_pow d.ne' _).trans (Nat.le_mul_of_pos_right _ pos)
  have mul := lev.depth c hp fits
  have ls : 8*L ≤ s := by
    rw [lev.width]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have ss : s ≤ R*s := Nat.le_mul_of_pos_left _ (by omega)
  have mm := Nat.le_self_pow (by decide : 2 ≠ 0) M
  refine ⟨first_safe (by change 8*L ≤ b;omega) (by change 8 ≤ b;omega),
    step_safe (r₁.trans a) (show s ≤ b by omega) (show R*s ≤ b by omega),?_⟩
  exact (test_safe pos (show 0 < R by omega) d hp hq).widen
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r₁ _))

theorem frame_test {I Y X : Type} [Fintype I] [DecidableEq I] {F : Frame I Y X}
    {s s' p q : ℕ} {y z : Y} (h : F.Good y s p) (k : F.Good z s' q)
    (size : Fintype.card I ≤ n) (pos : 0 < n) (hr : 0 < R) (d : 0 < D) :
    Safe (R^D*n) (testCode D) (R,p,q) :=
  test_safe pos hr d (h.bound size) (k.bound size)

end FastLDMI.Steps.Arithmetic
