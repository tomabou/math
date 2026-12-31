import NR53.Schedule

/-! O and O0. One extra search and a final non-reflected block are
included. A reflection of width w contributes 1+w/√r. -/
set_option autoImplicit false
namespace NR53.Ordinary
variable {F : Type} [Field F] {r p L q t : ℕ} {A : Mat F r p}
  {B J K : Selection p} {S T : Selection r}

noncomputable def units (r q t : ℕ) : ℝ :=
  2 + 2*(cubefloor r:ℝ) + 2*q + t / Real.sqrt r

theorem cubic_sqrt (n : ℕ) : (cubefloor n:ℝ) ≤ Real.sqrt n := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast cubic_sq n

theorem Tour.limits (h : Tour A B L (cubefloor r) J S K T q t)
    (hr : 0 < r) {c z : ℕ} (hz : cubefloor r ≤ z)
    (cap : L ≤ c*cubefloor r*z) :
    units r q t ≤ (10+60*c:ℝ)*z*logFactor r := by
  let P := cubefloor r
  let k := logFactor r
  have hp : 0 < P := cubic_pos hr
  have g := h.total
  have g₁ : P * (2+2*P+2*q) + t ≤ (10+60*c)*P*z*k := by
    have a : P * (2+2*P) ≤ 4*P^2 := by nlinarith
    have b : P^2 ≤ P*z*k := by
      rw [pow_two]
      exact (Nat.mul_le_mul_left P hz).trans
        (Nat.le_mul_of_pos_right _ (logFactor_pos r))
    have b' : P^2*k ≤ P*z*k := Nat.mul_le_mul_right k
      (by rw [pow_two]; exact Nat.mul_le_mul_left P hz)
    have l : L*k ≤ c*P*z*k := Nat.mul_le_mul_right _ cap
    change t ≤ 12*L*k ∧ P*q ≤ 24*L*k + 3*P^2*k at g
    obtain ⟨u,v⟩ := g
    have w : P*(2+2*P+2*q)+t ≤ 10*(P*z*k)+60*(c*P*z*k) := by
      rw [mul_add P (2+2*P),show P*(2*q)=2*(P*q) by ring]
      rw [mul_assoc (12:ℕ)] at u
      rw [mul_assoc (24:ℕ),mul_assoc (3:ℕ)] at v
      omega
    exact w.trans_eq (by ring)
  have pt : (0:ℝ) < P := by positivity
  have rt : (0:ℝ) < r := by positivity
  have a : (P:ℝ) * (t / Real.sqrt r) ≤ t := by
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos_of_pos rt),mul_comm]
    exact mul_le_mul_of_nonneg_left (cubic_sqrt _) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ pt
  change (P:ℝ)*(2 + 2*P + 2*q + t/Real.sqrt r) ≤ (P:ℝ)*((10+60*c)*z*k)
  rw [mul_add,show (P:ℝ)*((10+60*c)*z*k) = (10+60*c)*P*z*k by ring]
  apply (add_le_add le_rfl a).trans
  exact_mod_cast g₁

theorem Tour.all (h : Tour A B r (cubefloor r) J S K T q t) (hr : 0 < r) :
    units r q t ≤ 490*(r:ℝ)^((2:ℝ)/3)*logFactor r := by
  have le : cubefloor r ≤ cubefloor r^2 :=
    Nat.le_self_pow (by decide) _
  have u := h.limits hr le
    (c := 8) (by rw [mul_assoc,← pow_succ']; exact cubic_bound hr)
  have e : ((cubefloor r^2:ℕ):ℝ) ≤ (r:ℝ)^((2:ℝ)/3) := by
    rw [Nat.cast_pow,show (2:ℝ)/3 = (1/3)*(2:ℕ) by norm_num,
      Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (cubic_rpow r) 2
  norm_num at u
  rw [Nat.cast_pow] at e
  exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (by norm_num)) (by positivity))

end NR53.Ordinary
