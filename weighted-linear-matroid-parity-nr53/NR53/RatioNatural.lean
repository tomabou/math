import NR53.RootWidth
import Mathlib.Analysis.Real.Sqrt

/-! The dimension arithmetic shared by block-size selection and scalar product dispatch. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
variable {F : Type} [Field F]

theorem fixed_power [DecidableEq F] (k : ℕ) :
    Fixed F (fun n : ℕ => n^k) := by
  induction k with
  | zero => simpa using Fixed.num (F := F) (X := ℕ) 1
  | succ k h => simpa only [pow_succ] using h.times Fixed.var

end NR53.Interval

namespace NR53.Ordinary.Route.SquareRoot
variable {I : Type*} {T : I → ℝ} {r : ℕ}

theorem pos (h : 0 < r) : 0 < Nat.sqrt r :=
  Nat.le_sqrt.mpr (by simpa using (show 1 ≤ r from h))

theorem square (r : ℕ) : Nat.sqrt r ^ 2 ≤ r := by
  rw [pow_two]
  exact Nat.sqrt_le _

theorem lower (h : 0 < r) : r ≤ 4*Nat.sqrt r ^ 2 := by
  have e : Nat.sqrt r+1 ≤ 2*Nat.sqrt r := by have := pos h;omega
  have l := Nat.mul_le_mul e e
  rw [show (2*Nat.sqrt r)*(2*Nat.sqrt r) = 4*Nat.sqrt r^2 by ring] at l
  exact (Nat.lt_succ_sqrt r).le.trans l

theorem paid_sqrt (F : Type) [Field F] [DecidableEq F] (r : I → ℕ)
    (k : Budget T) (e : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F r (fun i => Nat.sqrt (r i)) T := by
  let U := fun i => T i + T i
  have h : Budget U := fun i => (k i).trans (le_add_of_nonneg_right (zero_le_one.trans (k i)))
  have r₀ := (Fixed.var (F:=F) (X:=ℕ)).inc (.num 1)
  have b := (r₀.paid r h).seq (paid_roof F (fun i => r i+1) h (fun _ => Nat.succ_pos _)
    (fun i => by rw [Nat.cast_add,Nat.cast_one];exact add_le_add (e i) (k i)))
  apply ((b.thenFixed (Fixed.var.dec (.num 1)) h).grow 2
    (fun i => by rw [Nat.cast_ofNat,two_mul])).congr
  intro i
  simp [roof]

theorem sqrt_le (r : ℕ) : (Nat.sqrt r:ℝ) ≤ Real.sqrt r := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast square r

end NR53.Ordinary.Route.SquareRoot
