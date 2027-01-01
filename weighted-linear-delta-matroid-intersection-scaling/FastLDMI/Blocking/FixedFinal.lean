import FastLDMI.Blocking.FixedBounds

/-! A capped cardinality solver from any alternating table. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}

open Phase

/-- Proof parameter. -/
def levels (n : ℕ) : ℕ := Nat.log2 (3*n) + 1

theorem levels_gt (_hn : 0 < n) : 3*n < 2^levels n := by
  exact Nat.lt_log2_self

theorem threshold_sq :
    Fintype.card I ≤ threshold T I * threshold T I := by
  have h := Nat.lt_succ_sqrt (bankSize T I)
  unfold threshold
  rw [bankSize_eq] at h ⊢
  simp only [Nat.succ_eq_add_one] at h
  omega

theorem threshold_levels :
    threshold T I < 2^levels (width T I) := by
  refine lt_of_le_of_lt ?_ (levels_gt width_pos)
  have h := bank_le (T:=T) (I:=I)
  unfold threshold
  have := Nat.sqrt_le_self (bankSize T I)
  omega

theorem budget_trace (h : Realizes g ε X Y C D) {out : Answer T I} {ps : List Phase}
    (ht : Trace M live cap out ps) :
    Budget ε Y C D (width T I) ps ≤
      rate Y C D ε *
        (15 * ((levels (width T I):ℝ)+1) * (width T I:ℝ)^((5:ℝ)/2+ε)) := by
  have hp := ht.profile 0 (fun _ _ _ _ => Nat.zero_le _)
  have hg : total Phase.gains ps ≤ width T I := by
    rw [← ht.gains, width_eq]
    have := Finset.card_le_univ out.1
    have := ht.cards
    omega
  have hl : total Phase.gains ps < 2^levels (width T I) := by
    refine lt_of_le_of_lt ?_ (levels_gt width_pos)
    omega
  have hs : Fintype.card I + total Phase.gains ps ≤ threshold T I * threshold T I := by
    have h' := Nat.lt_succ_sqrt (bankSize T I)
    unfold threshold
    rw [bankSize_eq] at h' ⊢
    simp only [Nat.succ_eq_add_one] at h'
    have := Finset.card_le_univ out.1
    have := ht.cards
    rw [← ht.gains]
    omega
  have ha := hp.work hl threshold_levels (Nat.succ_pos _) le_rfl hs
  have hb := hp.bound_flips hl
  have hb' : total Phase.bill ps ≤ 2 * (levels (width T I) + 1) * width T I := by
    rw [total_bill]
    have hlo : Fintype.card I + total Phase.gains ps ≤ width T I := by
      have hm := Finset.card_le_univ out.1
      have hc := ht.cards
      rw [← ht.gains,width_eq]
      omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ hlo)
    rw [Nat.mul_add]
    exact Nat.add_le_add hb (Nat.le_mul_of_pos_left _ (by omega))
  exact mul_le_mul_of_nonneg_left
    (charge_le width_pos (threshold_le width_pos bank_le) ha hb') (rate_pos h).le

def finalRate (Y C D E ε : ℝ) : ℝ :=
  15 * rate Y C D ε * E

theorem absorb (h : Realizes g ε X Y C D) (hn : 0 < n)
    {E : ℝ} (hE : ((levels n:ℝ)+1) ≤ E * (n:ℝ)^ε) :
    rate Y C D ε * (15 * ((levels n:ℝ)+1) * (n:ℝ)^((5:ℝ)/2+ε)) ≤
    finalRate Y C D E ε * (n:ℝ)^((5:ℝ)/2+2*ε) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht := rate_pos h
  calc
    _ ≤ rate Y C D ε * (15 * (E * (n:ℝ)^ε) * (n:ℝ)^((5:ℝ)/2+ε)) := by
      gcongr
    _ = 15 * rate Y C D ε * E * ((n:ℝ)^ε * (n:ℝ)^((5:ℝ)/2+ε)) := by ring
    _ = _ := by
      rw [←Real.rpow_add hn', show ε + ((5:ℝ)/2+ε) = 5/2+2*ε by ring]
      rfl

theorem solve_spec (h : Realizes g ε X Y C D) (tt : Axis T) (ii : Axis I)
    (hM : Alt M) (live : Finset T) (cap : ℕ)
    {E : ℝ} (hE : ∀ n : ℕ, 0 < n → ((levels n:ℝ)+1) ≤ E * (n:ℝ)^ε) :
    let y := solve g tt ii M live cap
    Done M live cap y.value ∧
      (y.cost:ℝ) ≤ finalRate Y C D E ε * (width T I:ℝ)^((5:ℝ)/2+2*ε) := by
  obtain ⟨ps,ht,hc⟩ := solve_bounds h tt ii hM live cap
  exact ⟨ht.done, hc.trans ((budget_trace h ht).trans (absorb h width_pos (hE _ width_pos)))⟩

end
end FastLDMI.Blocking.Fixed
