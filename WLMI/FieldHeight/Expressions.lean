import WLMI.History.Inputs
import WLMI.Height.Frames
import WLMI.PivotBits.Affine

/-!
# A structural sufficient condition for small field values

The annotation counts one at an input leaf, one plus the larger
annotation at a sum, and the sum of the annotations at a product.
Negation is free. It bounds formal degree and also allows repeated
addition or subtraction without unfolding sharing into a tree-size
estimate. The semantics use only the two matrices, zero and one.
-/
noncomputable section
namespace WLMI.FieldHeight
open Height PivotBits
variable {S : ℚ → Prop} {a b c d k : ℕ} {x y : ℚ}

inductive Expression (S : ℚ → Prop) : ℕ → ℚ → Prop
  | zero : Expression S 0 0
  | one : Expression S 0 1
  | input {x : ℚ} (h : S x) : Expression S 1 x
  | pad {m : ℕ} {x : ℚ} (h : Expression S m x) : Expression S (m+1) x
  | neg {m : ℕ} {x : ℚ} (h : Expression S m x) : Expression S m (-x)
  | add {m : ℕ} {x y : ℚ} (h : Expression S m x) (j : Expression S m y) : Expression S (m+1) (x+y)
  | mul {m n : ℕ} {x y : ℚ} (h : Expression S m x) (j : Expression S n y) : Expression S (m+n) (x*y)

theorem Expression.mono (h : Expression S a x) (he : a ≤ b) : Expression S b x := by
  induction he with
  | refl => exact h
  | step _ ih => exact ih.pad

/-- Existing minor, product and elimination estimates can all be
instantiated in this syntactic gauge, without a numerical size premise. -/
def syntaxGauge (S : ℚ → Prop) : Gauge ℚ where
  short := Expression S
  loss := 0
  mono h hx := hx.mono h
  zero m := Expression.zero.mono (Nat.zero_le m)
  one := .one
  neg hx := hx.neg
  plus hx hy := hx.add hy
  times hx hy := hx.mul hy

theorem Expression.cleared (h : Expression S a x)
    (hd : d ≤ 2^b) (hs : ∀ x, S x → WeightBits.AtDen d b x) :
    WeightBits.AtDen (d^a) ((b+1)*a) x := by
  induction h with
  | zero => exact WeightBits.AtDen.zero ..
  | one => exact WeightBits.AtDen.one (by simp)
  | input h => rw [pow_one,mul_one]; exact (hs _ h).mono (by omega)
  | @pad m x _ ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (ih.scale hd).mono (by omega)
  | neg _ ih => exact ih.neg
  | @add m x y _ _ ih ij =>
    rw [pow_succ,Nat.mul_succ,show (b+1)*m+(b+1) = (b+1)*m+1+b by omega]
    exact (ih.add ij).scale hd
  | mul _ _ ih ij =>
    rw [pow_add,Nat.mul_add]
    exact ih.mul ij

theorem Expression.height (h : Expression S a x)
    (hd : 0 < d) (hb : d ≤ 2^b) (hs : ∀ x, S x → WeightBits.AtDen d b x) :
    WeightBits.Height x ((b+1)*a) := by
  apply (h.cleared hb hs).height (pow_pos hd _)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))) _

/-- The denominator may be shared with an entire family. -/
def Fraction (S : ℚ → Prop) (m : ℕ) (x : ℚ) :=
  ∃ e : ℚ, e ≠ 0 ∧ Expression S m e ∧ Expression S m (e*x)

theorem Fraction.height (h : Fraction S a x)
    (hd : 0 < d) (hb : d ≤ 2^b) (hs : ∀ x, S x → WeightBits.AtDen d b x) :
    WeightBits.Height x ((b+1)*a + (b+1)*a) := by
  obtain ⟨e,he,he',hx⟩ := h
  have h' := (hx.height hd hb hs).div (he'.height hd hb hs)
  rwa [mul_div_cancel_left₀ _ he] at h'

theorem joint_fraction {P : ℚ → Prop} (h : Joint (syntaxGauge S) P a) (hx : P x) :
    Fraction S a x := by
  obtain ⟨e,he,hg,hx'⟩ := h
  exact ⟨e,he,hg,hx' _ hx⟩

theorem table_fraction {I J : Type} {A : Matrix I J ℚ}
    (h : Table (syntaxGauge S) A a) (i : I) (j : J) : Fraction S a (A i j) :=
  joint_fraction ((joint_cells _).mpr h) ⟨i,j,rfl⟩

end WLMI.FieldHeight
