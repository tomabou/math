import NR15.Shear.Result

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

def work (a b h n c p : ℕ) :=
  (a+h+2)*(h+logFactor a+2+b*(c+5)) + n*h*p

def price (δ : ℝ) (a b h n c p : ℕ) :=
  ((h*h:ℕ):ℝ)^δ * ((2*work a b h n c p:ℕ):ℝ)

def units (x : Chart F) (n c p : ℕ) := work (size x) (cols x) (limit x) n c p

theorem bound_pivots (d : Ready x n c p) : fee x (c+p) ≤ 2*units x n c p := by
  let a := size x
  let b := cols x
  let h := limit x
  let k := len x
  have z : k+1 ≤ a+h+2 := by have : k ≤ h := d.inner; omega
  have y : k+1+b*(c+1) ≤ h+logFactor a+2+b*(c+5) := by
    apply Nat.add_le_add
    · have : k ≤ h := d.inner; omega
    · exact Nat.mul_le_mul_left _ (by omega)
  have v : k*b ≤ n*h := (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul d.horizontal d.inner)
  have w := Nat.mul_le_mul_right p v
  have g := Nat.mul_le_mul z y
  change 2*k*(k+b*(c+p+1)+1)+1 ≤ 2*((a+h+2)*(h+logFactor a+2+b*(c+5))+n*h*p)
  nlinarith only [g,w,Nat.zero_le k,Nat.zero_le (b*(c+1))]

theorem bound_blocks (d : Ready x n c p) :
    Sweep.bill (batch (layout x)) n c p ≤ 2*units x n c p := by
  let a := size x
  let b := cols x
  let h := limit x
  let k := len x
  have z : a+1 ≤ a+h+2 := by omega
  have y : k+2+b*(c+5) ≤ h+logFactor a+2+b*(c+5) := by
    have : k ≤ h := d.inner; omega
  have g := Nat.mul_le_mul z y
  change a*(k+1)+1 + (a*(b*(c+4+1)+1)+1) + 2*n*h*p ≤
    2*((a+h+2)*(h+logFactor a+2+b*(c+5))+n*h*p)
  have w := Nat.zero_le ((a+1)*(k+2+b*(c+5)))
  nlinarith only [g,w,Nat.zero_le k,Nat.zero_le (b*(c+5))]

theorem pricing (d : Ready x n c p) (q : 0 ≤ δ) :
    ((units x n c p:ℕ):ℝ) ≤ price δ (size x) (cols x) (limit x) n c p := by
  apply le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)))
  exact le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos d.pos d.pos)) q)


end NR15.Shear
