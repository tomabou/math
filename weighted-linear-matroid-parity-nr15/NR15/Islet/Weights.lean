import NR15.Islet.Owned

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


structure Allowed (x : Front.Data F) (f : Mem Bool) (v : ℝ) : Prop extends Shape x f where
  due : (price x f:ℝ) ≤ v

namespace Allowed
variable {B : ℝ} (g : Allowed x f B)
include g

theorem size_le : (x.1.1:ℝ)+1 ≤ B :=
  le_trans (by unfold price; exact_mod_cast Nat.le_add_right _ _) g.due

theorem one : 1 ≤ B := by linarith [g.size_le,Nat.cast_nonneg (α:=ℝ) x.1.1]

theorem total : (x.1.1:ℝ) ≤ B := by linarith [g.size_le]

theorem black : (x.1.2:ℝ) ≤ B := (Nat.cast_le.mpr g.width).trans g.total

theorem fit : Fit (compress x f) (main x f) (Rake.choose (compress x f) (main x f)) :=
  g.toShape.fit _

theorem weight : ticket (compress x f) (Rake.choose (compress x f) (main x f)) ≤ 400*price x f := by
  let K := Scan.keep (compress x f) (Rake.choose (compress x f) (main x f))
  have v (n) (p : n ≤ x.1.1) :
      cells K n ≤ rest x f (main x f) n + 3 :=
    (few (compress x f) _ n p).trans_eq (congrArg (·+3) (out x f _ p))
  have w := Nat.mul_le_mul_left x.1.1 (v _ g.width)
  have u := Nat.mul_le_mul_left x.1.2 (v _ le_rfl)
  change 40*effort x.1.1 x.1.2 K ≤ _
  unfold effort price loss
  linarith only [w,u,cells_le K x.1.1,cells_le K x.1.2,g.width,
    Nat.zero_le (rest x f (main x f) x.1.1*x.1.2),
    Nat.zero_le (rest x f (main x f) x.1.2*x.1.1)]

theorem cost : (ticket (compress x f) (Rake.choose (compress x f) (main x f)):ℝ) ≤ (400:ℕ)*B :=
  (Nat.cast_le.mpr g.weight).trans (by rw [Nat.cast_mul];exact mul_le_mul_of_nonneg_left g.due (by positivity))
end Allowed


end NR15.Islet
