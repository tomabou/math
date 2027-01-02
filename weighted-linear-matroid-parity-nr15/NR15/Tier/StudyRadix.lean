import NR15.Tier.Price

/-! Additive integer tie breaking for every pair of labels at once.
These integers certify the common order; the program never needs them. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Radix
open NR53 Finset Classical Incidence
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ}

def radix (I : Type) [Fintype I] := 2*(Fintype.card I : ℤ) + 2
def weight (k : I → ℕ) (i : I) := radix I ^ k i
def prior (k : I → ℕ) (j i : I) := if k i < k j then 2*weight k i else 0
def code (k : I → ℕ) (a : I → ℕ) := ∑ i, (a i : ℤ)*weight k i

theorem high : 1 < radix I := by unfold radix;omega

theorem pos (k : I → ℕ) (i : I) : 0 < weight k i := by
  have : 0 < radix I := lt_trans zero_lt_one high
  exact pow_pos this _

theorem above (j : I) : ∑ i, prior k j i < weight k j := by
  by_cases z : k j = 0
  · simp [prior,weight,z]
  obtain ⟨d,m⟩ := Nat.exists_eq_succ_of_ne_zero z
  have q : 0 < radix I ^ d := pow_pos (lt_trans zero_lt_one high) _
  have w (i) : prior k j i ≤ 2 * radix I ^ d := by
    rw [prior,m]
    split
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ high.le (by omega)) (by decide)
    positivity
  refine (sum_le_sum (fun i _ => w i)).trans_lt ?_
  rw [sum_const,card_univ,nsmul_eq_mul,weight,m,pow_succ]
  change _ < _ * (2*(Fintype.card I : ℤ) + 2)
  nlinarith only [q]

theorem better {a b : I → ℕ} (p : ∀ i, a i ≤ 2) {j : I}
    (v : a j < b j) (h : ∀ i, b i < a i → k i < k j) : code k a < code k b := by
  let d := fun i => (b i:ℤ)*weight k i - (a i:ℤ)*weight k i + prior k j i
  have nn (i) : 0 ≤ d i := by
    have q := pos k i
    unfold d prior
    split
    · have r : (a i:ℤ) ≤ 2 := by exact_mod_cast p i
      have u := Int.natCast_nonneg (b i)
      nlinarith only [u,r,q]
    have n : (a i:ℤ) ≤ b i := by exact_mod_cast not_lt.mp (mt (h i) ‹_›)
    nlinarith only [n,q]
  have l : weight k j ≤ d j := by
    have m : (a j:ℤ)+1 ≤ b j := by omega
    unfold d prior
    rw [ite_eq_right (lt_irrefl _)]
    nlinarith only [pos k j,m]
  have t := (above (k:=k) j).trans_le (l.trans
    (single_le_sum (f:=d) (fun i _ => nn i) (mem_univ j)))
  rw [show (∑ i, d i) = code k b - code k a + ∑ i, prior k j i from by
    simp only [d,code,sum_add_distrib,sum_sub_distrib]] at t
  omega

theorem recover (v : Function.Injective k) {a b : I → ℕ}
    (p : ∀ i, a i ≤ 2) (q : ∀ i, b i ≤ 2) (e : code k a = code k b) : a = b := by
  by_contra n
  obtain ⟨i,g⟩ := Function.ne_iff.mp n
  obtain ⟨j,w,m⟩ := exists_max_image (univ.filter (fun i => a i ≠ b i)) k
    ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  have t (i) (d : a i ≠ b i) (y : i ≠ j) : k i < k j :=
    (m _ (mem_filter.mpr ⟨mem_univ _,d⟩)).lt_of_ne (fun u => y (v u))
  rcases lt_or_gt_of_ne (mem_filter.mp w).2 with r|r
  · exact e.not_lt (better p r (fun i d => t i d.ne' (by rintro rfl;exact d.not_ge r.le)))
  exact e.not_gt (better q r (fun i d => t i d.ne (by rintro rfl;exact d.not_ge r.le)))

end NR15.Tier.Study.Radix
