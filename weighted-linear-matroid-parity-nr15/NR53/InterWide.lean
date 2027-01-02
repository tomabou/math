import NR53.InterTime
import NR53.InterProduct
import NR53.TierSize

/-! Execute a finite decision tree of integer tests. Its depth depends on the desired slack only. No real exponent is evaluated by the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s δ : ℝ}
variable {m n b k j : ℕ}

private theorem inter_price (hm : 0 < m) {a c : ℝ} (h : a ≤ s+c)
    (z : (m:ℝ)^c ≤ interUnits m b) : wideTime a m n ≤ interTime s m b n := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have f : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold interTime wideTime
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le f (by linarith : a-1 ≤ c+(s-1))).trans ?_
  rw [Real.rpow_add mp]
  exact mul_le_mul_of_nonneg_right z (by positivity)

private theorem inter_pick (p : 0 < k) (d : 0 < δ) (price : 2+δ+1/(4*(k:ℝ)) ≤ s)
    (le : j ≤ k) (x : I → Job F) (t : I → ℕ)
    (hm : ∀ i, 0 < (x i).1.1) (ht : ∀ i, (x i).1.1 ≤ t i)
    (hb : ∀ i, (x i).1.2 ≤ (x i).1.1) (a : ∀ i, (x i).1.2^(2*k) ≤ (x i).1.1^(k+j)) :
    Paid F (fun i => (x i,t i)) (fun i => wide (x i) (t i))
      (fun i => interTime s (x i).1.1 (x i).1.2 (t i)) := by
  have u : (0:ℝ) ≤ 1/(4*(k:ℝ)) := by positivity
  have c : 2 ≤ s := by linarith
  induction j generalizing I with
  | zero =>
    have b := (Formula.inter_product F p le d).wide
      (le_add_of_le_of_nonneg (by linarith) (by positivity)) x t hm ht hb a
    exact b.mono (fun i => inter_price (c:=0) (hm i) (by simp;linarith)
      (by rw [Real.rpow_zero]; exact inter_one ..))
  | succ j ih =>
    let v := Fixed.var (F:=F) (X:=Job F × ℕ)
    let test := (v.fst.fst.snd.seq (Interval.fixed_power (2*k))).atMost
      (v.fst.fst.fst.seq (Interval.fixed_power (k+j)))
    have B := ((Budget.of_nat hm).mul (Budget.of_nat fun i => (hm i).trans_le (ht i))).grow
      (fun i => inter_cover (b:=(x i).1.2) (hm i) c)
    apply Paid.split (p:=fun i => decide ((x i).1.2^(2*k) ≤ (x i).1.1^(k+j))) B
      (test.paid _ B)
    · let D := {i : I // decide ((x i).1.2^(2*k) ≤ (x i).1.1^(k+j)) = true}
      exact ih (by omega) (fun i : D => x i.val) (fun i => t i.val)
        (fun i => hm i.val) (fun i => ht i.val) (fun i => hb i.val)
        (fun i => of_decide_eq_true i.property)
    · have b := (Formula.inter_product F p le d).wide
        (le_add_of_le_of_nonneg (by linarith) (by positivity)) x t hm ht hb a
      apply (b.pull Subtype.val).mono
      intro i
      refine inter_price (hm i.val) ?_ (inter_factor (j:=j) p (hm i.val)
        (le_of_not_ge (fun g => i.property (decide_eq_true g))))
      rw [Nat.cast_succ,add_div]
      linarith

theorem inter_wide (hs : 2 < s) (x : I → Job F) (t : I → ℕ)
    (hm : ∀ i, 0 < (x i).1.1) (ht : ∀ i, (x i).1.1 ≤ t i)
    (hb : ∀ i, (x i).1.2 ≤ (x i).1.1) :
    Paid F (fun i => (x i,t i)) (fun i => wide (x i) (t i))
      (fun i => interTime s (x i).1.1 (x i).1.2 (t i)) := by
  let δ := (s-2)/2
  have d : 0 < δ := by unfold δ; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have z : (0:ℝ) < k := lt_trans (by positivity) hk
  have y := (div_lt_iff₀ d).mp hk
  have price : 2+δ+1/(4*(k:ℝ)) ≤ s := by
    have q : 1/(4*(k:ℝ)) ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold δ at q ⊢
    linarith
  apply inter_pick (j:=k) (by exact_mod_cast z : 0 < k) d price le_rfl x t hm ht hb
  intro i
  rw [← two_mul]
  exact Nat.pow_le_pow_left (hb i) _

end NR53
