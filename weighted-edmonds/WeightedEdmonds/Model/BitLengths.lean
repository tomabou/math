import WeightedEdmonds.Compression.Weights
import WeightedEdmonds.Model.Extension
import WeightedEdmonds.Model.Trace

/-!
# The binary length of a dense rational input

Two dimensions, signed weights, and each reduced numerator (including
its sign bit) and denominator once. No padding, weight bound, or height
advice is included. The estimate also covers zero-dimensional inputs.
-/
noncomputable section
namespace WeightedEdmonds
open Cost RCost WScaling WScaling.Polynomial
open Finset

def rationalBits (a : ℚ) : ℕ := ib a.num + nb a.den

def matrixBits {m : ℕ} (A : Square m ℚ) : ℕ :=
  ∑ i, ∑ j, rationalBits (A i j)

def inputBits {d : ℕ} (x : Raw d ℚ) : ℕ :=
  nb x.n + nb x.m + (∑ i, ib (x.w i)) + matrixBits x.C + ∑ k, matrixBits (x.A k)

variable {d n m : ℕ}

private theorem sup_sum (a : Fin n → ℕ) : univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun _ hi => single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi

private theorem count {a b : Fin n → ℕ} (h : ∀ i, 1 + a i ≤ b i) :
    n + univ.sup a ≤ ∑ i, b i := by
  have he : ∑ _ : Fin n, (1:ℕ) = n := by simp
  exact (Nat.add_le_add he.ge (sup_sum a)).trans
    (by rw [← sum_add_distrib]; exact sum_le_sum fun i _ => h i)

theorem matrix_bound (A : Square m ℚ) :
    m + Raw.span Rational.height A ≤ matrixBits A := by
  apply count
  intro i
  refine (Nat.add_le_add (show 1 ≤ m from Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) le_rfl).trans (count ?_)
  intro j
  unfold rationalBits ib Rational.height
  omega

theorem weights_bound (w : Weight n) :
    n + nb (norm w) ≤ (∑ i, ib (w i)) + 1 := by
  let a (i : Fin n) := nb (w i).natAbs
  have hn : nb (norm w) ≤ univ.sup a + 1 :=
    nb_of_le (norm_le w fun i => (lt_two_nb _).le.trans
      (Nat.pow_le_pow_right (by decide) (le_sup (f := a) (mem_univ i))))
  have hh : n + univ.sup a ≤ ∑ i, ib (w i) :=
    count fun i => (Nat.add_comm 1 (a i)).le
  omega

theorem input_bound (x : Raw d ℚ) : x.bits Rational.height ≤ inputBits x := by
  have hm := matrix_bound x.C
  have hw := weights_bound x.w
  have ha : univ.sup (fun i => Raw.span Rational.height (x.A i)) ≤
      ∑ i, matrixBits (x.A i) :=
    (sup_sum _).trans (sum_le_sum fun i _ =>
      (Nat.le_add_left _ _).trans (matrix_bound (x.A i)))
  have hn : 1 ≤ nb x.n := by unfold nb; omega
  unfold Raw.bits Raw.size Raw.header Raw.peak inputBits
  omega

/-- Maximum length of a single scalar, including array lengths. A
rational counts the full signed numerator and denominator together. -/
def scalarBits (v : Val ℚ) := v.height rationalBits

theorem scalar_bound (v : Val ℚ) : scalarBits v ≤ 2 * v.height Rational.height + 1 := by
  unfold scalarBits
  induction v with
  | nat | int => simp only [Val.height]; omega
  | fld a => exact Rational.signed_bits a
  | pair a b ih jh => simp only [Val.height]; omega
  | vec n f ih =>
    simp only [Val.height]
    refine max_le (by omega) (Finset.sup_le ?_)
    intro i hi
    have he := le_sup (f := fun j => (f j).height Rational.height) hi
    exact (ih i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (he.trans
      (le_max_right ..))) _)

end WeightedEdmonds

end

/-! From a peak bound on the instrumented semantics to an explicit
bound on the two sides of every recorded primitive instruction. -/
noncomputable section
namespace WeightedEdmonds
open Cost Cost.Trace RCost

variable {d : ℕ} {K : Type} [Field K]

theorem measured (p : Prog) (x : Raw d K) (H : K → ℕ) (h0 : H 0 ≤ 2)
    {t : ℕ} (ht : (p.run H (Strong.input x)).peak ≤ (x.bits H + 2)^t) :
    Align H ((x.bits H + 2)^(t+1)) (execute p (Strong.input x)) (p.run H (Strong.input x)) := by
  have hz : x.bits H + 2 ≤ (x.bits H + 2)^(t+1) :=
    Nat.le_self_pow (by omega) _
  have lo := (Nat.le_add_left 2 (x.bits H)).trans hz
  exact aligned ⟨lo,h0.trans lo⟩ p _ ((Strong.input_le H x).trans hz)
    (ht.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

theorem rational_measure (x : Raw d ℚ) {t : ℕ} {v : Val ℚ}
    (h : v.height Rational.height ≤ (x.bits Rational.height + 2)^(t+1)) :
    scalarBits v ≤ (inputBits x + 2)^(t+3) := by
  have hl := h.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (input_bound x) _) _)
  have hp : 0 < (inputBits x + 2)^(t+1) := Nat.pow_pos (by omega)
  refine (scalar_bound v).trans ?_
  rw [show t + 3 = t + 1 + 2 by omega,pow_add]
  have hh : 4 ≤ (inputBits x + 2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ inputBits x + 2) 2
  exact le_trans (by omega) (Nat.mul_le_mul_left _ hh)

end WeightedEdmonds

end
