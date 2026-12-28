import GMP.Restart
import GMP.Time.Scale

/-!
# Accounting for a phase trace

At a given length the entries of the list are the tables built by the
algorithm. In the last range a successful single search is one entry.
The final failed search is charged separately. The two inequalities
recorded in a trace are the progress and distance invariants. Neither
of them is a running-time hypothesis.
-/

namespace GMP.Time

noncomputable section

open Finset

/-- A ledger of the numbers of successes and the outstanding deficit at
each length. The lower bound on a shortest length is valid at skipped
lengths as well. -/
structure Trace (n : ℕ) where
  tables : ℕ → List Restart.Entry
  gap : ℕ → ℕ
  spent : ∀ ℓ, 0 < ℓ → Restart.total (tables ℓ) + gap (ℓ+1) ≤ gap ℓ
  distance : ∀ ℓ, 0 < ℓ → gap ℓ * ℓ ≤ n

variable {n m ℓ k : ℕ} {A : Finset ℕ}

/-- Harmonic mass of a remaining deficit. -/
def mass (k : ℕ) : ℝ := ∑ i ∈ range k, ((i : ℝ) + 1)⁻¹

theorem mass_nonneg (k : ℕ) : 0 ≤ mass k := by
  unfold mass
  exact sum_nonneg (fun i _ => by positivity)

theorem mass_mono : Monotone mass := by
  intro a b h
  unfold mass
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by positivity)

theorem mass_le (hn : 0 < n) : mass n ≤ 2 * W n := by
  have h : mass n = (harmonic n : ℝ) := by
    simp [mass, harmonic, Rat.cast_sum, Rat.cast_inv]
  rw [h]
  exact (harmonic_le_one_add_log n).trans (by linarith [W_one hn, log_le_W hn])

/-- Multiplying a harmonic difference by the initial deficit pays for
all successful augmentations between the two deficits. -/
theorem mass_step {a b d : ℕ} (h : a + b ≤ d) :
    (a : ℝ) ≤ (d : ℝ) * (mass d - mass b) := by
  have hb : b ≤ d := by omega
  unfold mass
  rw [← sum_Ico_eq_sub _ hb, mul_sum]
  calc
    _ ≤ ((d-b : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    _ = ∑ _i ∈ Ico b d, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hle : (i : ℝ)+1 ≤ d := by
        exact_mod_cast (show i+1 ≤ d from (mem_Ico.mp hi).2)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa using hle

/-- A telescoping bound for an arbitrary subset of the positive lengths.
It is useful both for success counts and for harmonic charges. -/
theorem sum_by_difference (F g : ℕ → ℝ) (hA : ∀ i ∈ A, k ≤ i)
    (hF : ∀ i, 0 ≤ F i)
    (hg : ∀ i, k ≤ i → 0 ≤ g i ∧ g i ≤ F i - F (i+1)) :
    ∑ i ∈ A, g i ≤ F k := by
  let b := k + A.sup id + 1
  have hkb : k ≤ b := by unfold b; omega
  have hsub : A ⊆ Ico k b := by
    intro i hi
    have hu : i ≤ A.sup id := le_sup (f := id) hi
    exact mem_Ico.mpr ⟨hA _ hi, by unfold b; omega⟩
  calc
    _ ≤ ∑ i ∈ Ico k b, g i :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => (hg _ (mem_Ico.mp hi).1).1)
    _ ≤ ∑ i ∈ Ico k b, (F i - F (i+1)) :=
      sum_le_sum (fun i hi => (hg _ (mem_Ico.mp hi).1).2)
    _ = F k - F b := by
      simpa only [neg_sub_neg] using (sum_Ico_sub (fun i => - F i) hkb)
    _ ≤ _ := sub_le_self _ (hF b)

/-- Every length in a finite set lies below a real cutoff. -/
theorem length_count {a : ℝ} (ha : 0 ≤ a) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, (i : ℝ) ≤ a) : (A.card : ℝ) ≤ a := by
  have hs : A ⊆ Icc 1 ⌊a⌋₊ := fun i hi =>
    mem_Icc.mpr ⟨hpos _ hi, Nat.le_floor (hA _ hi)⟩
  have hcard := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le ha)

namespace Trace

variable (t : Trace n)

/-- Total number of successes at a length. -/
def wins (ℓ : ℕ) := Restart.total (t.tables ℓ)

/-- Harmonic charge assigned to all tables at a length. -/
def charge (ℓ : ℕ) : ℝ := mass (t.gap ℓ) - mass (t.gap (ℓ+1))

theorem gap_next (hℓ : 0 < ℓ) : t.gap (ℓ+1) ≤ t.gap ℓ := by
  have := t.spent ℓ hℓ
  omega

theorem wins_le (hℓ : 0 < ℓ) : t.wins ℓ ≤ n := by
  have h := t.spent ℓ hℓ
  have hh : t.gap ℓ ≤ t.gap ℓ * ℓ := Nat.le_mul_of_pos_right _ hℓ
  unfold wins
  exact le_trans (by omega : Restart.total (t.tables ℓ) ≤ t.gap ℓ) (hh.trans (t.distance ℓ hℓ))

theorem charge_nonneg (hℓ : 0 < ℓ) : 0 ≤ t.charge ℓ :=
  sub_nonneg.mpr (mass_mono (t.gap_next hℓ))

theorem pay_wins (hℓ : 0 < ℓ) : (t.wins ℓ : ℝ) ≤ (t.gap ℓ : ℝ) * t.charge ℓ :=
  mass_step (t.spent ℓ hℓ)

theorem sum_charge (hn : 0 < n) (hA : ∀ i ∈ A, 0 < i) :
    ∑ i ∈ A, t.charge i ≤ 2 * W n := by
  have h1 : t.gap 1 ≤ n := by simpa using t.distance 1 (by decide)
  calc
    _ ≤ mass (t.gap 1) :=
      sum_by_difference (fun i => mass (t.gap i)) t.charge (k := 1) hA
        (fun _ => mass_nonneg _) (fun i hi => ⟨t.charge_nonneg hi, le_rfl⟩)
    _ ≤ mass n := mass_mono h1
    _ ≤ _ := mass_le hn

theorem sum_wins (hk : 0 < k) (hA : ∀ i ∈ A, k ≤ i) :
    ∑ i ∈ A, (t.wins i : ℝ) ≤ t.gap k := by
  refine sum_by_difference (fun i => (t.gap i : ℝ)) (fun i => (t.wins i : ℝ))
    hA (fun _ => Nat.cast_nonneg _) ?_
  intro i hi
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [le_sub_iff_add_le]
  unfold wins
  exact_mod_cast t.spent i (hk.trans_le hi)

/-- On any set of lengths bounded below by a nonnegative real number,
the total number of augmentations obeys the distance bound at the first
length in the set. -/
theorem weighted_wins {a : ℝ} (ha : 0 ≤ a) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, a ≤ (i : ℝ)) :
    (∑ i ∈ A, (t.wins i : ℝ)) * a ≤ n := by
  obtain hempty | hne := A.eq_empty_or_nonempty
  · simp [hempty]
  let j := A.min' hne
  have hj : j ∈ A := A.min'_mem hne
  calc
    _ ≤ (t.gap j : ℝ) * j :=
      mul_le_mul (t.sum_wins (hpos j hj) (fun i hi => A.min'_le _ hi))
        (hA j hj) ha (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast t.distance j (hpos j hj)

/-- The sum of successful single-search lengths over an arbitrary
subset of the positive lengths is at most twice n times the bit width. -/
theorem length_sum (hn : 0 < n) (hA : ∀ i ∈ A, 0 < i) :
    ∑ i ∈ A, (t.wins i : ℝ) * i ≤ n * (2 * W n) := by
  calc
    _ ≤ ∑ i ∈ A, (n : ℝ) * t.charge i := by
      apply sum_le_sum
      intro i hi
      have hi' := hA i hi
      calc
        _ ≤ ((t.gap i : ℝ) * t.charge i) * i :=
          mul_le_mul_of_nonneg_right (t.pay_wins hi') (Nat.cast_nonneg _)
        _ = ((t.gap i : ℝ) * i) * t.charge i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast t.distance i hi')
          (t.charge_nonneg hi')
    _ = (n : ℝ) * ∑ i ∈ A, t.charge i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (t.sum_charge hn hA) (Nat.cast_nonneg _)

end Trace

end

end GMP.Time
