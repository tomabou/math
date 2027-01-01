module

public import Delta.Coefficients

/-!
Partial column linearization. Split columns of A by s. At the corresponding
inner slot k, split the shifted entry z^(kd) B by t. This uses only one
ordinary polynomial matrix multiplication, even for very unequal shifts.
-/
@[expose] public section

namespace Delta
open Polynomial Matrix Finset View
noncomputable section
variable {F W I J K : Type*} [Field F] {d n k : ℕ}

def part (d l : ℕ) (p : F[X]) := take d (skip (l*d) p)

theorem part_low (p : F[X]) (l : ℕ) (hk : k < d) :
    (part d l p).coeff k = p.coeff (k+l*d) := by
  rw [part, take_low _ hk, skip_coeff]

theorem part_high (p : F[X]) (l : ℕ) (hk : d ≤ k) : (part d l p).coeff k = 0 :=
  take_high _ hk

theorem part_only (p : F[X]) (l : ℕ) (hne : k/d ≠ l) :
    (X^(l*d) * part d l p).coeff k = 0 := by
  rw [coeff_X_pow_mul']
  split
  next h => exact part_high _ _ (by
    by_contra! hh
    apply hne
    exact Nat.div_eq_of_lt_le h (by rw [add_mul, one_mul]; omega))
  next => rfl

/-- The length condition is stated directly so this lemma also works for
padded coefficient sequences used in the Fourier transform. -/
theorem assemble {p : F[X]} (hd : 0 < d) (hn : p.natDegree < n*d) :
    (∑ l : Fin n, X^(l.val*d) * part d l.val p) = p := by
  ext k
  rw [finsetSum_coeff]
  by_cases hk : k/d < n
  · let i : Fin n := ⟨k/d, hk⟩
    rw [sum_eq_single i]
    · have hi : i.val*d ≤ k := Nat.div_mul_le_self k d
      have hlt : k-i.val*d < d := by
        have hh : k < (i.val + 1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
        rw [add_mul,one_mul] at hh
        omega
      rw [coeff_X_pow_mul', ite_eq_left hi, part_low _ _ hlt, Nat.sub_add_cancel hi]
    · intro l _ hl; exact part_only _ _ (fun he => hl (Fin.ext he.symm))
    · simp
  · have hle : n*d ≤ k := (Nat.le_div_iff_mul_le hd).mp (le_of_not_gt hk)
    rw [coeff_eq_zero_of_natDegree_lt (hn.trans_le hle)]
    exact sum_eq_zero fun l _ => part_only _ _ (fun he => hk (he.symm ▸ l.isLt))

abbrev Pieces (s : J → ℕ) (d : ℕ) := (j : J) × Fin (s j / d + 1)

def splitCols (s : J → ℕ) (d : ℕ) (A : Matrix I J F[X]) : Matrix I (Pieces s d) F[X] :=
  of fun i j => part d j.2.val (A i j.1)

def mergeCols (s : J → ℕ) (d : ℕ) (A : Matrix I (Pieces s d) F[X]) : Matrix I J F[X] :=
  of fun i j => ∑ k : Fin (s j / d + 1), X^(k.val*d) * A i ⟨j,k⟩

def shiftedRows (s : J → ℕ) (d : ℕ) (B : Matrix J K F[X]) : Matrix (Pieces s d) K F[X] :=
  of fun i j => X^(i.2.val*d) * B i.1 j

theorem split_small (s : J → ℕ) (d) (A : Matrix I J F[X]) : Small (splitCols s d A) d :=
  fun _ _ => take_degree _ _

theorem merge_split {A : Matrix I J F[X]} {s : J → ℕ} (h : Bound A 0 s) (hd : 0 < d) :
    mergeCols s d (splitCols s d A) = A := by
  ext i j : 1
  exact assemble hd ((h i j).erase.trans_lt
    ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)))

theorem bound_shifted {s : J → ℕ} {t : K → ℕ} {B : Matrix J K F[X]}
    (h : Bound B s t) (hd : 0 < d) : Bound (shiftedRows s d B) 0 t := by
  intro i j hn
  change X^(i.2.val*d) * B i.1 j ≠ 0 at hn
  have hB := h i.1 j (mul_ne_zero_iff.mp hn).2
  have hk : i.2.val * d ≤ s i.1 := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ i.2.isLt)
  simp only [shiftedRows, of_apply, Pi.zero_apply, zero_add]
  exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

theorem merge_mul [Fintype J] (A : Matrix I J F[X]) (t : K → ℕ)
    (B : Matrix J (Pieces t d) F[X]) :
    mergeCols t d (A*B) = A * mergeCols t d B := by
  ext i j : 1
  simp only [mergeCols, of_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem split_shifted [Fintype J] (A : Matrix I J F[X]) (s : J → ℕ)
    (d : ℕ) (B : Matrix J K F[X]) :
    splitCols s d A * shiftedRows s d B = mergeCols s d (splitCols s d A) * B := by
  ext i j : 1
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.mul_apply]
  simp only [mergeCols, of_apply, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [shiftedRows,of_apply]; ring

theorem linearize [Fintype J] {s : J → ℕ} {t : K → ℕ}
    {A : Matrix I J F[X]} {B : Matrix J K F[X]}
    (ha : Bound A 0 s) (hb : Bound B s t) (hd : 0 < d) :
    mergeCols t d (splitCols s d A * splitCols t d (shiftedRows s d B)) = A * B := by
  rw [merge_mul, merge_split (bound_shifted hb hd) hd, split_shifted, merge_split ha hd]

theorem pieces_card [Fintype J] (s : J → ℕ) {b D : ℕ} (hs : mass s ≤ D)
    (hj : Fintype.card J ≤ b) (hd : 0 < d) (hD : D ≤ b*d) : Fintype.card (Pieces s d) ≤ 2*b := by
  have h : (∑ j, s j / d) * d ≤ b*d := by
    rw [Finset.sum_mul]
    exact (sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans (hs.trans hD)
  have hh := Nat.le_of_mul_le_mul_right h hd
  simp only [Pieces, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul, mul_one]
  omega

theorem block_size {D b : ℕ} (hb : 0 < b) (h : b ≤ D) :
    ∃ d, 0 < d ∧ d ≤ D ∧ D ≤ b*d ∧ b*d ≤ 2*D := by
  refine ⟨(D-1)/b+1, Nat.succ_pos _, by have := Nat.div_le_self (D-1) b; omega, ?_, ?_⟩
  · have hh := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((D-1)/b))
    rw [mul_comm]; exact Nat.le_trans (by omega : D ≤ (D-1).succ) hh
  · rw [mul_add,mul_one]
    have := Nat.mul_div_le (D-1) b; omega

variable {Γ : View W F}

theorem View.HasP.split {A : W → Matrix I J F[X]} (ha : Γ.HasP A) (s : J → ℕ) (d) :
    Γ.HasP fun w => splitCols s d (A w) := by
  intro i j k
  by_cases hk : k < d
  · exact (ha i j.1 (k+j.2.val*d)).congr fun _ _ => (part_low _ _ hk).symm
  · exact Γ.zero.congr fun _ _ => (part_high _ _ (le_of_not_gt hk)).symm

theorem View.HasP.shifted {B : W → Matrix J K F[X]} (hb : Γ.HasP B) (s : J → ℕ) (d) :
    Γ.HasP fun w => shiftedRows s d (B w) := by
  intro i j k
  simp only [shiftedRows, of_apply, coeff_X_pow_mul']
  by_cases h : i.2.val*d ≤ k
  · simp only [h, ↓reduceIte]; exact hb _ _ _
  · simp only [h, ↓reduceIte]; exact Γ.zero

end
end Delta
