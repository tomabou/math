import NR15.Canvas.Cost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phys NR53.Phys.Bands Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Nested.Grove} {i j k n h t r l d c D m : ℕ} {s : ℝ}
  {x : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x.width)}

theorem overhead (a : i ≤ n) (b : c ≤ n) (e : 2*(d+l+1) ≤ h*h) (v : logFactor m ≤ 8*logFactor n)
    (p : 0 < n) : extras i c d l m ≤ bill n h l := by
  have w : (n:ℝ)+1 ≤ 2*n := by
    have : (1:ℝ) ≤ n := Nat.one_le_cast.mpr p
    linarith
  have y := logFactor_mono b
  have z : (logFactor m:ℝ) ≤ 8*logFactor n := by exact_mod_cast v
  have r : (i:ℝ)+1 ≤ 2*n := (add_le_add_left (Nat.cast_le.mpr a) _).trans w
  have t : (d:ℝ)+l+1 ≤ (h:ℝ)*h/2 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast e
  unfold extras bill
  refine (mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 20))
    (add_le_add (Nat.cast_le.mpr b) (mul_le_mul r (add_le_add_left
      (add_le_add (Nat.cast_le.mpr y) z) _) (by positivity) (by positivity)))
    (by positivity) (by positivity)).trans ?_
  rw [← sub_nonneg]; ring_nf; positivity

def runs (d l : ℕ) := 4*d+2+l
def slots (d l : ℕ) := l+2*runs d l+1

structure Allowance (a : Operand F) (l n h D m : ℕ) : Prop where
  depth : Shallow a D
  rank : slots #(rowSet a.2.width a.1) l ≤ h*h
  size : a.2.width + 2*runs #(rowSet a.2.width a.1) l + 1 ≤ n
  height : D ≤ h
  cap : h*h ≤ n
  expand : a.2.count ≤ n
  entries : logFactor m ≤ 8*logFactor n


end NR15.Canvas
