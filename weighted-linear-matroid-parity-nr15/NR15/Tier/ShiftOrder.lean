import NR15.Tier.ShiftStage
import NR53.SpinCommute

/-! The original price difference is the most significant part,
then the negative number of flipped pairs. Final marks can only
break ties left after both comparisons. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Shift.Task
open NR53 NR53.Phase NR53.Wedge NR15.Digit Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] (t : Task F)
  {σ : ℝ} (s : Passes F σ) {J K : Selection t.x.pairs}

def raw (i : Fin t.x.pairs) := t.adjusted i.val
def offset (J : Selection t.x.pairs) := cost t.x.weight (t.seed ∆ J) - cost t.x.weight t.seed
def final : Fin t.x.pairs → ℤ := currentCost (t.result s).1 (t.result s).2
def power := (2:ℤ)^(logFactor t.x.rows+1)

theorem strict : (t.x.rows:ℤ) + 2 < t.power := by
  unfold power logFactor
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t.x.rows+2))

theorem flips (J : Selection t.x.pairs) :
    cost t.raw (t.seed ∆ J) - cost t.raw t.seed =
      factor t.x.rows * t.offset J - J.card := by
  have eq (i) : Spin.signedFee t.raw t.seed i =
      factor t.x.rows * Spin.signedFee t.x.weight t.seed i - 1 := by
    unfold Spin.signedFee seed Input.decode raw adjusted Input.weight
    by_cases h : t.a.1 i.val = true <;> simp [h] <;> ring
  unfold offset cost
  rw [← Spin.symm_price,← Spin.symm_price]
  simp only [eq,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]

theorem normalized (J : Selection t.x.pairs) :
    cost (t.final s) J =
      4*(t.power * cost t.raw J) - 4*cost (mark (fun i => decide (i ∈ t.x.decode (t.result s).2.2.1))) J := by
  let c : Fin t.x.pairs → ℤ := (t.result s).1.weight
  change cost (workCost c (fun i => decide (i ∈ t.x.decode (t.result s).2.2.1))) J = _
  have e : c = fun i => t.power * t.raw i := by
    funext i
    exact t.frame_fee (logFactor t.x.rows+1) i
  rw [work_formula,e]
  simp only [cost,mul_sum]

theorem ordered (cap : J.card ≤ t.x.rows + 2)
    (le : cost (t.final s) J ≤ cost (t.final s) K) :
    cost t.raw J ≤ cost t.raw K := by
  rw [t.normalized,t.normalized] at le
  by_contra! h
  have m := mark_bounds (fun i => decide (i ∈ t.x.decode (t.result s).2.2.1)) J
  have n := mark_bounds (fun i => decide (i ∈ t.x.decode (t.result s).2.2.1)) K
  have p := t.strict
  have y := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h)
    (show 0 ≤ t.power by omega)
  linarith only [le,m.2,n.1,y,p,show (J.card:ℤ) ≤ t.x.rows + 2 by exact_mod_cast cap]

theorem refine_order (cap : J.card ≤ 2*(t.x.rows+1))
    (count : (t.seed ∆ J).card ≤ t.x.rows + 2)
    (le : cost (t.final s) (t.seed ∆ J) ≤ cost (t.final s) (t.seed ∆ K)) :
    t.offset J ≤ t.offset K ∧ (t.offset J = t.offset K → K.card ≤ J.card) := by
  have a := t.flips J
  have b := t.flips K
  have u : (factor t.x.rows:ℤ)*t.offset J - J.card ≤
      factor t.x.rows*t.offset K - K.card := by
    rw [← a,← b]
    exact sub_le_sub (t.ordered s count le) le_rfl
  refine ⟨?_,fun e => ?_⟩
  · by_contra! h
    have y := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h)
      (Int.natCast_nonneg (factor t.x.rows))
    rw [mul_add,mul_one] at y
    have v : (J.card:ℤ) < factor t.x.rows := by unfold factor;omega
    omega
  · rw [e] at u
    omega

def Unique : Prop :=
  ∀ J, CompletePairs t.x.matrix J → J ≠ t.seed → cost t.x.weight t.seed < cost t.x.weight J

theorem cap (b : CompletePairs t.x.matrix J) : (t.seed ∆ J).card ≤ t.x.rows := by
  have h : 2 * t.seed.card = t.x.rows := t.stamp.basis.2
  have p := b.2
  exact (card_le_card Finset.symmDiff_subset_union).trans
    ((card_union_le _ _).trans (by omega))

theorem remains (h : t.Unique) (b : CompletePairs t.x.matrix J) (n : J ≠ t.seed) :
    cost (t.final s) t.seed < cost (t.final s) J := by
  by_contra! g
  have u : t.seed ∆ (t.seed ∆ J) = J := symmDiff_symmDiff_cancel_left ..
  have v := t.refine_order s (J := t.seed ∆ J) (K := ∅)
    ((t.cap b).trans (by omega)) (by rw [u];have := b.2;omega)
    (by rw [u,show t.seed ∆ ∅ = t.seed by simp];exact g)
  have e := v.1
  rw [offset,offset,u,show t.seed ∆ ∅ = t.seed by simp] at e
  exact (h _ b n).not_ge ((sub_le_sub_iff_right _).mp e)

theorem fixed (h : t.Unique) : t.x.decode (t.result s).2.1 = t.seed := by
  obtain ⟨b,v⟩ := Stamp.optimal (t.valid s).1
  by_contra n
  exact (t.remains s h b n).not_ge (v _ t.stamp.basis)

end NR15.Tier.Shift.Task
