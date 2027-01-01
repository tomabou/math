import FastLDMI.TS2.Rates.Tuning

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

def span (a c : ℕ) := (a+1)*root (a+1)*(eighth (a+1)+c)
def mass (a c : ℕ) := (a+1)^2*root (a+1)*(eighth (a+1)+c)
def block (m : ℕ) := 8*m+4

theorem root_mono (e : n ≤ m) : root n ≤ root m := Nat.succ_le_succ (Nat.sqrt_le_sqrt e)
theorem root_cover (n : ℕ) : n ≤ root n ^ 2 := (Nat.lt_succ_sqrt' n).le
theorem quarter_cover (n : ℕ) : n ≤ quarter n ^ 4 := by
  calc
    _ ≤ (root n)^2 := root_cover n
    _ ≤ (quarter n ^ 2)^2 := Nat.pow_le_pow_left (root_cover _) _
    _ = _ := by rw [← pow_mul]

theorem quarter_le (n : ℕ) : quarter n ≤ 2*root n := by
  have h : quarter n ^ 2 ≤ 4*root n := root_sq (root_pos n)
  nlinarith [root_pos n]

theorem eighth_pos (n : ℕ) : 0 < eighth n := root_pos _
theorem eighth_mono (e : n ≤ m) : eighth n ≤ eighth m :=
  root_mono (root_mono (root_mono e))

theorem span_mono (e : n ≤ m) (f : k ≤ c) : span n k ≤ span m c := by
  have z := Nat.add_le_add_right e 1
  exact Nat.mul_le_mul (Nat.mul_le_mul z (root_mono z)) (Nat.add_le_add (eighth_mono z) f)

theorem space (a c : ℕ) : (a+1)*root (a+1) ≤ span a c :=
  Nat.le_mul_of_pos_right _ (Nat.add_pos_left (eighth_pos _) _)

theorem dim (a c : ℕ) : a+1 ≤ span a c :=
  (Nat.le_mul_of_pos_right _ (root_pos _)).trans (space a c)

theorem volume (a c : ℕ) : mass a c = (a+1)*span a c := by unfold mass span;ring

theorem area (a c : ℕ) : (a+1)^2 ≤ mass a c := by
  rw [volume,sq]
  exact Nat.mul_le_mul_left _ (dim a c)

theorem area_pos (a c : ℕ) : 0 < mass a c :=
  (pow_pos (Nat.succ_pos _) _).trans_le (area a c)

theorem local_mass (p : 0 < m) (e : m ≤ a) (c : ℕ) :
    mass m c ≤ 2*span a c*m := by
  rw [volume]
  exact (Nat.mul_le_mul (show m+1 ≤ 2*m by omega)
    (span_mono e (le_refl c))).trans_eq (by ring)

end Rates
end
end FastLDMI.TS2
