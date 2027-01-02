import NR15.Matrix.Multiply
import NR15.Matrix.Grid

/-!
Compile a finite choice among all shapes that have bounded exponents.
The hypotheses include no payment for real arithmetic. The exponents
seen by the analysis need not be values available to the program.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Rect
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {I : Type*} {F X Y : Type} [Field F] [DecidableEq F]
  {R n m l : I → ℕ} {T : I → ℝ} {input : I → X} {result : I → Y}
  {M N : I → Grid F} {d A : ℕ}

theorem by_three (b : Budget T) (hn : Paid F input n T) (hm : Paid F input m T)
    (hl : Paid F input l T) (an : ∀ i, n i ≤ A) (bm : ∀ i, m i ≤ A) (cl : ∀ i, l i ≤ A)
    (step : ∀ a b c, Paid F (fun i : {i // n i = a ∧ m i = b ∧ l i = c} => input i)
      (fun i => result i) (fun i => T i)) :
    Paid F input result T := by
  apply by_nat b hn an
  intro x
  let f := fun i : {i // n i = x} => i.val
  apply by_nat (b.pull f) (hm.pull f) (fun i => bm (f i))
  intro y
  let g := fun i : {i // m (f i) = y} => f i.val
  apply by_nat (b.pull g) (hl.pull g) (fun i => cl (g i))
  intro z
  exact (step x y z).pull (fun i : {i // l (g i) = z} =>
    ⟨g i.val,i.val.val.property,i.val.property,i.property⟩)

theorem branch {a b c : ℕ} {p : I → ℝ} (hd : 0 < d) (pos : ∀ i, 0 < R i)
    (an : ∀ i, n i ≤ unit d (R i)^a) (bm : ∀ i, m i ≤ unit d (R i)^b)
    (cl : ∀ i, l i ≤ unit d (R i)^c)
    (fee : ∀ i, U a b c + 1 ≤ (d:ℝ) * p i)
    (cap : ∀ i, (R i:ℝ)^(p i) ≤ T i)
    (hu : Paid F input (fun i => unit d (R i)) T)
    (hn : Paid F input n T) (hl : Paid F input l T)
    (hm : Paid F input m T) (hM : Paid F input M T) (hN : Paid F input N T) :
    Paid F input (fun i => multiply (M i) (N i) (n i) (l i) (m i)) T := by
  let s := U a b c+1
  have hp : 1 ≤ s := by
    have h : 0 ≤ U a b c :=
      le_trans (by positivity) (TensorRule.pairs (by positivity) (by positivity) (by positivity))
    unfold s; linarith
  let C := ⌈(↑(2^d*3:ℕ):ℝ)^(s/d)⌉₊+1
  let V := fun i => (C:ℝ)*T i
  have bound : ∀ i, (unit d (R i):ℝ)^s ≤ V i := by
    intro i
    refine (scaled_cost hd (pos i) (zero_le_one.trans hp) (fee i)).trans ?_
    refine mul_le_mul ?_ (cap i) (by positivity) (by positivity)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have bigger : ∀ i, T i ≤ V i := by
    intro i
    exact le_mul_of_one_le_left ((show 0 ≤ (R i:ℝ)^(p i) by positivity).trans (cap _))
      (by exact_mod_cast (show 1 ≤ C from Nat.succ_pos _))
  have sizes : ∀ i, (unit d (R i):ℝ) ≤ V i := by
    intro i
    apply le_trans _ (bound i)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ unit d (R i) by exact_mod_cast (unit_big d (R i)).le) hp
  apply Paid.grow (T:=V) (k:=C) _ (fun i => le_rfl)
  exact pay_multiply (lt_add_of_pos_right _ zero_lt_one) (fun i => Nat.zero_lt_of_lt
    (unit_big d (R i))) bound sizes an bm cl (hu.mono bigger) (hn.mono bigger)
    (hl.mono bigger) (hm.mono bigger) (hM.mono bigger) (hN.mono bigger)

theorem grid_cap {x : I → ℝ} (hd : 0 < d) (pos : ∀ i, 0 < R i)
    (small : ∀ i, x i ≤ A) (fit : ∀ i, (n i:ℝ) ≤ (R i:ℝ)^(x i)) :
    ∀ i, n i ≤ unit d (R i)^(d*A) := by
  intro i
  have v := (fit i).trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast pos i) (small i))
  rw [rpow_natCast] at v
  rw [pow_mul]
  exact (show n i ≤ (R i)^A by exact_mod_cast v).trans
    (Nat.pow_le_pow_left (unit_covers hd _) A)

end NR15.Rect
