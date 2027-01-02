import NR15.Press.Estimate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phase NR53.Wedge NR53.Branched.Rescan.Period
open scoped Classical symmDiff
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n m r p h k b i j d l c D : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {v : Addr} {e u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d₀ : Packing.IndexStack F} {y : Branched.Sheet F}

namespace Room
variable (w₀ : Room δ h k n)
include w₀
theorem rect : (n:ℝ) ≤ h*(h:ℝ)*n :=
  le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr w₀.pos) (Nat.one_le_cast.mpr w₀.pos))
theorem opening (u : i+4 ≤ n) (p₀ : 2*d+2 ≤ h*h) (v : c ≤ n)
    (w : logFactor m ≤ 8*logFactor n) :
    openingLimit i d c m ≤ bill δ h k n := by
  have a : (i:ℝ)+4 ≤ n := by exact_mod_cast u
  have b : (i:ℝ)+1 ≤ n := by linarith
  have e : (c:ℝ) ≤ n := Nat.cast_le.mpr v
  have q : 2*(d:ℝ)+2 ≤ h*(h:ℝ) := by exact_mod_cast p₀
  have f := w₀.rect
  have y : (i:ℝ)+12*(i*(2*d+2)+2*c)+4 ≤ 37*(h*(h:ℝ)*n) := by
    have g := mul_le_mul q (show (i:ℝ) ≤ n by linarith) (by positivity) (by positivity)
    linarith only [a,e,g,f]
  have j : (logFactor i:ℝ)+logFactor m ≤ 9*logFactor n := by
    have g := logFactor_mono (by omega : i ≤ n)
    exact_mod_cast (by omega : logFactor i + logFactor m ≤ 9*logFactor n)
  have b' := mul_le_mul y j (by positivity) (by positivity)
  have d' := mul_le_mul (show (d:ℝ)+1 ≤ h*h by linarith) b (by positivity) (by positivity)
  unfold openingLimit readLimit Reduce.line
  push_cast
  linarith only [b',d',e,f,w₀.block,Nat.cast_nonneg (α:=ℝ) n,
    show (0:ℝ) ≤ h*h*n*logFactor n by positivity]

theorem copy_le (u : i+j+d+1 ≤ n) : (i:ℝ)+j+d+1 ≤ bill δ h k n :=
  le_trans (by exact_mod_cast u) w₀.line

theorem writing (u : i+1 ≤ n) (p₀ : d+b+1 ≤ h*h) (v : c ≤ n) :
    translation i c b + ((d:ℝ)+b+1)*(i+1:ℝ) ≤ bill δ h k n := by
  have f : ((d:ℝ)+b+1) ≤ h*(h:ℝ) := by exact_mod_cast p₀
  have l : (b:ℝ)+1 ≤ h*(h:ℝ) := by linarith
  have y : (i:ℝ)+1 ≤ n := by exact_mod_cast u
  have t : (i:ℝ)+c+1 ≤ 2*n := by linarith [show (c:ℝ) ≤ n from Nat.cast_le.mpr v]
  have r : (logFactor c:ℝ) ≤ logFactor n := Nat.cast_le.mpr (logFactor_mono v)
  unfold translation
  apply le_trans (add_le_add (add_le_add
    (mul_le_mul l (mul_le_mul y r (by positivity) (by positivity)) (by positivity) (by positivity))
    (mul_le_mul l t (by positivity) (by positivity)))
    (mul_le_mul f y (by positivity) (by positivity)))
  apply le_trans _ w₀.block
  rw [← sub_nonneg];ring_nf;positivity

end Room


end NR15.Press
