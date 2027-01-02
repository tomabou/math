import NR15.Shear.Use

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}
def shortBill (a b k h n c p : ℕ) :=
  (a+k+2)*(k+logFactor a+2+b*(c+5)) + n*h*p

def shortPrice (δ : ℝ) (a b k h n c p : ℕ) :=
  ((h*h:ℕ):ℝ)^δ * ((2*shortBill a b k h n c p:ℕ):ℝ)

def shortUnits (x : Chart F) (n c p : ℕ) := shortBill (size x) (cols x) (len x) (limit x) n c p

theorem short_pivots (d : Ready x n c p) : fee x (c+p) ≤ 2*shortUnits x n c p := by
  let a := size x
  let b := cols x
  let h := limit x
  let k := len x
  have z : k+1 ≤ a+k+2 := by have : k ≤ h := d.inner; omega
  have y : k+1+b*(c+1) ≤ k+logFactor a+2+b*(c+5) := by
    apply Nat.add_le_add
    · have : k ≤ h := d.inner; omega
    · exact Nat.mul_le_mul_left _ (by omega)
  have v : k*b ≤ n*h := (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul d.horizontal d.inner)
  have w := Nat.mul_le_mul_right p v
  have g := Nat.mul_le_mul z y
  change 2*k*(k+b*(c+p+1)+1)+1 ≤ 2*((a+k+2)*(k+logFactor a+2+b*(c+5))+n*h*p)
  nlinarith only [g,w,Nat.zero_le k,Nat.zero_le (b*(c+1))]

theorem short_blocks (d : Ready x n c p) :
    Sweep.bill (batch (layout x)) n c p ≤ 2*shortUnits x n c p := by
  let a := size x
  let b := cols x
  let h := limit x
  let k := len x
  have z : a+1 ≤ a+k+2 := by omega
  have y : k+2+b*(c+5) ≤ k+logFactor a+2+b*(c+5) := by
    have : k ≤ h := d.inner; omega
  have g := Nat.mul_le_mul z y
  change a*(k+1)+1 + (a*(b*(c+4+1)+1)+1) + 2*n*h*p ≤
    2*((a+k+2)*(k+logFactor a+2+b*(c+5))+n*h*p)
  have w := Nat.zero_le ((a+1)*(k+2+b*(c+5)))
  nlinarith only [g,w,Nat.zero_le k,Nat.zero_le (b*(c+5))]

theorem shortPricing (d : Ready x n c p) (q : 0 ≤ δ) :
    ((shortUnits x n c p:ℕ):ℝ) ≤ shortPrice δ (size x) (cols x) (len x) (limit x) n c p := by
  apply le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)))
  exact le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos d.pos d.pos)) q)



theorem shortRoom (d : Ready x n c p) (q : 0 ≤ δ) :
    Room δ x n c p (shortPrice δ (size x) (cols x) (len x) (limit x) n c p) := by
  have first : size x + 2 ≤ size x + len x + 2 := by omega
  have pre (u : ℕ) (w : u ≤ len x + logFactor (size x) + 2 + cols x * (c+5)) :
      ((size x+1:ℕ):ℝ) * (u:ℝ) ≤ (shortUnits x n c p:ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul ((Nat.le_succ _).trans first) w).trans
      (Nat.le_add_right _ _))
  have g := shortPricing d q
  have r : 1 ≤ ((limit x*limit x:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos d.pos d.pos)) q
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [area,Nat.cast_mul]; exact (pre _ (by have := d.inner; omega)).trans g
  · rw [Merge.price,← Nat.cast_add_one, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((Nat.mul_le_mul first (by omega)).trans
      (Nat.le_add_right _ _))).trans g
  · exact (Nat.cast_le.mpr (short_pivots d)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) r)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (short_blocks d)) (by positivity)
  · rw [area,Nat.cast_mul]
    have a := Nat.le_mul_of_pos_right (cols x) (show 0 < c+5 by omega)
    exact (pre _ (by omega)).trans g

theorem shortPaid (q : 0 < δ) (z : ι → Chart F) (n c p : ι → ℕ)
    (d : ∀ i, Ready (z i) (n i) (c i) (p i)) :
    Paid F z (fun i => out (z i))
      (fun i => shortPrice δ (size (z i)) (cols (z i)) (len (z i)) (limit (z i)) (n i) (c i) (p i)) :=
  paid_out q z n c p d fun i => shortRoom (d i) q.le



theorem shortClaim (q : 0 < δ) (z : ι → Chart F) (n c p : ι → ℕ)
    (d : ∀ i, Fits (z i) (n i) (c i) (p i)) :
    Paid F z (fun i => applied (z i))
      (fun i => shortPrice δ (size (z i)) (cols (z i)) (len (z i)) (limit (z i)) (n i) (c i) (p i)) := by
  refine ((pay_keyed z).mono ?_).seq (shortPaid q (fun i => keyed (z i)) n c p (fun i => (d i).ready))
  intro i
  exact (shortRoom (d i).ready q.le).box




end NR15.Shear
