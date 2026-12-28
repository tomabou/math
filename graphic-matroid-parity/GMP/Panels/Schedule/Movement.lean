import GMP.Panels.Schedule.Budget

/-!
# Envelope for day transitions

A full transition is charged only on success.  The short regime uses
the supply of original labels, the intermediate regimes use the
unrounded exponents of their caps, and both near-critical regimes use
the same polynomial remainder estimate.  In particular the packed
branch need not pay a polylogarithmic factor per scanned row.
-/

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

noncomputable section

def hMove (n ℓ c : ℕ) := scale n (1/64) * (ℓ:ℝ)^2 * W n^c

def jMove (n ℓ c : ℕ) (p q : ℝ) :=
  scale n (1/64) * ℓ * (Time.cap n ℓ p:ℝ)^(q-1) * W n^c

def qMove (n ℓ c : ℕ) := (ℓ:ℝ) * (size n ℓ:ℝ)^139 * W n^c

def motion (n ℓ c : ℕ) : ℝ :=
  if ℓ^8 ≤ n then hMove n ℓ c else
  if ℓ^13 ≤ n^3 then jMove n ℓ c (1/2) 2 else
  if ℓ^2000 ≤ n^999 then jMove n ℓ c (2/5) (5/2) else qMove n ℓ c

theorem motion_h (hi : (ℓ:ℝ) ≤ scale n (1/8)) :
    motion n ℓ c = hMove n ℓ c := by
  rw [motion,ite_eq_left (Policy.first_test.mpr hi)]

theorem motion_j2 (lo : scale n (1/8) < (ℓ:ℝ)) (hi : (ℓ:ℝ) ≤ scale n (3/13)) :
    motion n ℓ c = jMove n ℓ c (1/2) 2 := by
  rw [motion,ite_eq_right (mt Policy.first_test.mp lo.not_ge),ite_eq_left (Policy.second_test.mpr hi)]

theorem motion_j3 (hn : 0 < n) (lo : scale n (3/13) < (ℓ:ℝ)) (hi : (ℓ:ℝ) ≤ scale n cutoff) :
    motion n ℓ c = jMove n ℓ c (2/5) (5/2) := by
  have a : scale n (1/8) < (ℓ:ℝ) := (scale_mono hn (by norm_num)).trans_lt lo
  rw [motion,ite_eq_right (mt Policy.first_test.mp a.not_ge),
    ite_eq_right (mt Policy.second_test.mp lo.not_ge),ite_eq_left (Policy.third_test.mpr hi)]

theorem motion_q (hn : 0 < n) (lo : scale n cutoff < (ℓ:ℝ)) :
    motion n ℓ c = qMove n ℓ c := by
  have a : scale n (1/8) < (ℓ:ℝ) := (scale_mono hn (by norm_num [cutoff])).trans_lt lo
  have b : scale n (3/13) < (ℓ:ℝ) := (scale_mono hn (by norm_num [cutoff])).trans_lt lo
  rw [motion,ite_eq_right (mt Policy.first_test.mp a.not_ge),
    ite_eq_right (mt Policy.second_test.mp b.not_ge),
    ite_eq_right (mt Policy.third_test.mp lo.not_ge)]

end

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

theorem h_movement (le : d*ℓ ≤ m) :
    hMove n ℓ c*d ≤ hUnit n m c ℓ := by
  have s := scale_nonneg n (1/64)
  have w := W_nonneg n
  have bound : (d:ℝ)*ℓ ≤ m := by exact_mod_cast le
  apply le_trans _ (le_add_of_nonneg_left (search_ge_zero n m ℓ))
  calc
    _ = (d:ℝ)*ℓ*(ℓ*scale n (1/64)*W n^c) := by unfold hMove; ring
    _ ≤ (m:ℝ)*(ℓ*scale n (1/64)*W n^c) := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by ring

theorem j_movement {p q : ℝ} (hq : q ≠ 0) (le : d ≤ Time.cap n ℓ p) :
    jMove n ℓ c p q*d ≤ jUnit n m c ℓ p q := by
  have s := scale_nonneg n (1/64)
  have a := scale_nonneg n (1/4096)
  have w := W_nonneg n
  have bound : (Time.cap n ℓ p:ℝ)^(q-1)*d ≤ (Time.cap n ℓ p:ℝ)^q := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) (q-1))).trans
    rw [← Real.rpow_add_one' (Nat.cast_nonneg _) (show q-1+1 ≠ 0 by simpa),
      sub_add_cancel]
  apply le_trans _ (le_add_of_nonneg_left (search_ge_zero n m ℓ))
  rw [add_mul]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg m) a) (pow_nonneg w c)))
  calc
    _ = scale n (1/64) * ℓ * ((Time.cap n ℓ p:ℝ)^(q-1)*d)* W n^c := by unfold jMove; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bound (by positivity)) (pow_nonneg w _)

theorem q_movement (n ℓ c : ℕ) (le : d ≤ size n ℓ) :
    qMove n ℓ c*d ≤ ((ℓ:ℝ)*(size n ℓ:ℝ)^140 + scale n (4/5))*W n^c := by
  have a := scale_nonneg n (4/5)
  have w := W_nonneg n
  have bound : (size n ℓ:ℝ)^139*d ≤ (size n ℓ:ℝ)^140 := by
    rw [show 140 = 139+1 by decide,pow_succ _ 139]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (pow_nonneg (Nat.cast_nonneg _) _)
  calc
    _ = (ℓ:ℝ)*((size n ℓ:ℝ)^139*d)*W n^c := by
      unfold qMove
      rw [mul_right_comm (_ * _), mul_assoc (ℓ:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right a))
      (pow_nonneg w _)

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

def Match (c : ℕ) (D : ℝ) := ∀ {n m k : ℕ}, Shape n m k →
  motion n (2*k+1) c * days m k (Capped.cap n k) ≤ D*Outer.rate n m c (2*k+1)

theorem motion_rate (c : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ Match c D := by
  obtain ⟨E,nn,near⟩ := qError_le c
  refine ⟨1+E,by linarith,?_⟩
  intro n m k h
  let ℓ := 2*k+1
  have len : 0 < ℓ := Nat.succ_pos _
  have hn := h.vertices
  have pos := (zero_le_one.trans (Outer.one_rate hn h.pairs c ℓ))
  have major : Outer.rate n m c ℓ ≤ (1+E)*Outer.rate n m c ℓ :=
    le_mul_of_one_le_left pos (le_add_of_nonneg_right nn)
  have min := days_max m k (Capped.cap n k)
  change days m k (Capped.cap n k) ≤ Capped.limit n ℓ at min
  change motion n ℓ c * days m k (Capped.cap n k) ≤ (1+E)*Outer.rate n m c ℓ
  by_cases small : (ℓ:ℝ) ≤ scale n (1/8)
  · apply le_trans _ major
    rw [motion_h small,Outer.rate_h small]
    exact h_movement (days_volume _ _ _)
  have low := lt_of_not_ge small
  by_cases j2 : (ℓ:ℝ) ≤ scale n (3/13)
  · apply le_trans _ major
    rw [motion_j2 low j2,Outer.rate_j2 low j2]
    exact j_movement (by norm_num) (min.trans_eq (Capped.j2 hn len low j2).2)
  have mid := lt_of_not_ge j2
  by_cases j3 : (ℓ:ℝ) ≤ scale n cutoff
  · apply le_trans _ major
    rw [motion_j3 hn mid j3,Outer.rate_j3 hn mid j3]
    exact j_movement (by norm_num) ((min.trans_eq (Capped.j3 hn len mid j3).2).trans
      (Capped.j3_le_quota _ _))
  have top := lt_of_not_ge j3
  have cap := min.trans_eq (Capped.near hn len top (Outer.below_sqrt h.short)).2
  rw [motion_q hn top]
  apply (q_movement n ℓ c (cap.trans (Nat.le_add_right _ _))).trans
  apply (near hn h.dense top.le (Outer.below_sqrt h.short)).trans
  have cheap : (m:ℝ) ≤ Outer.rate n m c ℓ :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (W_one hn)).trans (width_rate _ _ _ _)
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) cheap (Nat.cast_nonneg _)
    (add_nonneg zero_le_one nn)

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

variable {D K : ℝ}

theorem Shape.bill (h : Shape n m k) (match_cost : Match c D) (nn : 0 ≤ K)
    (base : ((p+r : ℕ):ℝ) ≤ K*Outer.rate n m c (2*k+1))
    (move : (g:ℝ) ≤ K*motion n (2*k+1) c) :
    ((p+r+g*days m k (Capped.cap n k) : ℕ):ℝ) ≤
      ((1+D)*K)*Outer.rate n m c (2*k+1) := by
  rw [Nat.cast_add,Nat.cast_mul]
  have cost := (mul_le_mul_of_nonneg_right move
    (Nat.cast_nonneg (days m k (Capped.cap n k))))
  rw [mul_assoc] at cost
  exact (add_le_add base (cost.trans
    (mul_le_mul_of_nonneg_left (match_cost h) nn))).trans_eq (by ring)

theorem Shape.include_motion (h : Shape n m k) (major : 1 ≤ D) (match_cost : Match c D)
    (nn : 0 ≤ K) (base : ((p+r : ℕ):ℝ) ≤ K*Outer.rate n m c (2*k+1))
    (move : (g:ℝ) ≤ K*motion n (2*k+1) c)
    (entry : (e:ℝ) ≤ K*scalar n (2*k+1) c)
    (tariff : (f:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1))
    (price : (t:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1)) :
    ((p+(fixed n m k e f t + r + daily k e g f*days m k (Capped.cap n k)):ℕ):ℝ) ≤
      (100000+901*((1+D)*K))*Outer.rate n m c (2*k+1) := by
  have le : K ≤ (1+D)*K :=
    le_mul_of_one_le_left nn (le_add_of_nonneg_right (zero_le_one.trans major))
  have a := mul_le_mul_of_nonneg_right le (scalar_nonneg n (2*k+1) c)
  have b := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (spread n (2*k+1)))
  exact h.promote (nn.trans le) (h.bill match_cost nn base move) (entry.trans a)
    (tariff.trans b) (price.trans b)

end GMP.Panels.Budget
