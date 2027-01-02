import NR15.Press.Opening
import NR15.Press.Counts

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

theorem writing (a₀ : Branched.Full A w L J S e (z,x,v) d₀)
    (c₀ : Masks u K T) (f : Tight A w L J S K T)
    (w₀ : Room δ m k n) (u₀ : z.1.1.1.1.1 + 4 ≤ n)
    (p₀ : 7*z.1.1.1.1.2+3 ≤ m*m) (v₀ : tickets z ≤ n)
    (g : PressOK (sheet r p z v e u x)) :
    Shell.price (component (sheet r p z v e u x)) ≤ bill δ m k n := by
  have a := after_press a₀ c₀ f
  let y := sheet r p z v e u x
  let t := (copy (sent y)).1
  have c : t.count ≤ tickets z := direct_size z x
  have b : t.width + 1 ≤ n := by
    have := a.2.2
    exact Nat.add_le_add this (by decide : 1 ≤ 4) |>.trans u₀
  have d : t.rows + (clips y).1 + 1 ≤ m*m := by
    have e : (clips y).1 ≤ 6*z.1.1.1.1.2+2 := g.clipped.2
    have l : t.rows ≤ z.1.1.1.1.2 := a.2.1
    omega
  exact w₀.writing b d (c.trans v₀)

theorem crop (w₀ : Room δ m k n) (u₀ : z.1.1.1.1.1 + p + r + 1 ≤ n) :
    linear (sent (sheet r p z v e u x)).1 ≤ bill δ m k n :=
  w₀.copy_le u₀

theorem cover (w₀ : Room δ m k n) (u₀ : p + r + z.1.1.1.1.1 ≤ n)
    (q : PressOK (sheet r p z v e u x)) (b₀ : moves (sheet r p z v e u x) ≤ k) :
    Covered (rev (sheet r p z v e u x)) (bill δ m k n) := by
  let y := sheet r p z v e u x
  have b : span y = z.1.1.1.1.1 := q.1.1
  have l (i : ℕ) (v : i ≤ n) : (i:ℝ) ≤ bill δ m k n := (Nat.cast_le.mpr v).trans w₀.line
  have e : (k:ℝ)*n ≤ bill δ m k n :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (Nat.one_le_cast.mpr w₀.pos)) (by positivity)).trans w₀.floor
  have a : (moves y:ℝ) ≤ k := Nat.cast_le.mpr b₀
  have c : (span y:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  exact ⟨w₀.one,l p (by omega),l r (by omega),l z.1.1.1.1.1 (by omega),
    c.trans w₀.line,a.trans ((le_mul_of_one_le_right (by positivity)
      (Nat.one_le_cast.mpr w₀.space)).trans e),
    (mul_le_mul a c (by positivity) (by positivity)).trans e⟩


end NR15.Press
