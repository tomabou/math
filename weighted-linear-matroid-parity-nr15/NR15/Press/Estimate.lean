import NR15.Press.Budget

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

def bill (δ : ℝ) (h k n : ℕ) : ℝ :=
  1000 * (logFactor n + 1:ℝ) * Flag.Panel.fee δ h k n

structure Room (δ : ℝ) (h k n : ℕ) : Prop where
  pos : 0 < h
  le : h ≤ k
  space : 0 < n
  extra : 0 < δ

namespace Room
variable (w₀ : Room δ h k n)
include w₀

theorem batch : 1000 * (logFactor n + 1:ℝ) * (h*k*n:ℝ) ≤ bill δ h k n :=
  mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (Nat.one_le_cast.mpr w₀.pos) w₀.extra.le)) (by positivity)

theorem block : 1000 * (logFactor n + 1:ℝ) * (h*h*n:ℝ) ≤ bill δ h k n :=
  le_trans (by have := w₀.le; gcongr) w₀.batch

theorem floor : (h:ℝ)*k*n ≤ bill δ h k n := by
  refine le_trans (le_mul_of_one_le_left (by positivity) ?_) w₀.batch
  linarith only [Nat.cast_nonneg (α:=ℝ) (logFactor n)]

theorem line : (n:ℝ) ≤ bill δ h k n := by
  exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr w₀.pos) (Nat.one_le_cast.mpr (w₀.pos.trans_le w₀.le)))).trans w₀.floor

theorem one : 1 ≤ bill δ h k n :=
  (Nat.one_le_cast.mpr w₀.space).trans w₀.line

theorem canvas (q : h+l ≤ k) : Canvas.bill n h l ≤ bill δ h k n := by
  have : (h:ℝ)+l ≤ k := by exact_mod_cast q
  unfold Canvas.bill
  apply le_trans _ w₀.batch
  calc
    _ ≤ 200 * (n:ℝ)*h*k*((logFactor n:ℝ)+1) := by gcongr
    _ ≤ _ := by rw [← sub_nonneg]; ring_nf; positivity

theorem panel (q : i ≤ n) : Flag.Panel.fee δ h k i ≤ bill δ h k n := by
  apply le_trans (b:=Flag.Panel.fee δ h k n) (by unfold Flag.Panel.fee; gcongr)
  apply le_mul_of_one_le_left
  · unfold Flag.Panel.fee; positivity
  linarith only [Nat.cast_nonneg (α:=ℝ) (logFactor n)]
end Room


end NR15.Press
