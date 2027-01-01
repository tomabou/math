import FastLDMI.Audit.Mass.Effect

/-! # A common bound for all increases in one request -/

namespace FastLDMI.Audit.Mass
noncomputable section

def extra (n b : ℕ) := 32*(n+1)^3*(b+8)

variable {n a b : ℕ}

theorem cubic (h : a ≤ n) : a ≤ (n+1)^3 :=
  le_trans (by omega : a ≤ n+1) (Nat.le_self_pow (by decide) _)

theorem top_extra (n b : ℕ) : 32*(n:ℤ)^3 ≤ (extra n b : ℤ) := by
  unfold extra
  exact_mod_cast (by
    have g : 32*n^3 ≤ 32*(n+1)^3 := by gcongr;omega
    exact g.trans (Nat.le_mul_of_pos_right _ (by omega)) :
      32*n^3 ≤ 32*(n+1)^3*(b+8))

theorem tier_extra (h : a ≤ n) (b : ℕ) :
    10*(a:ℤ)*(b+4:ℤ) ≤ (extra n b : ℤ) := by
  unfold extra
  have g : 10*a*(b+4) ≤ 32*(n+1)^3*(b+8) := by
    have := cubic h
    gcongr <;> omega
  exact_mod_cast g

theorem stride_extra (h : a ≤ n) (b : ℕ) :
    a*(4*b:ℤ) ≤ (extra n b : ℤ) := by
  refine le_trans ?_ (tier_extra h b)
  rw [mul_comm 10,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

theorem tick_extra (h : a ≤ n) (b : ℕ) :
    a*(2:ℤ) ≤ (extra n b : ℤ) := by
  refine le_trans ?_ (tier_extra h b)
  rw [mul_comm 10,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

theorem flight_extra (h : a ≤ n) (b : ℕ) :
    2*n*(a*(4*b:ℤ)) ≤ (extra n b : ℤ) := by
  have g : n*a ≤ (n+1)^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul (le_trans (by omega : n ≤ n+1)
      (Nat.le_self_pow (by decide) _)) (by omega)
  have r : 8*(n*a)*b ≤ extra n b := by
    unfold extra
    gcongr <;> omega
  rw [show 2*n*(a*(4*b:ℤ)) = 8*((n:ℤ)*a)*b by ring]
  exact_mod_cast r

theorem budget {x y u : ℤ} (s : 0 ≤ x) (h : y ≤ x+u)
    (a : u ≤ (extra n b : ℤ)) : y ≤ 2*x+(extra n b : ℤ) := by omega

theorem paid {x y : ℤ} (s : 0 ≤ x) (h : y = x) (n b : ℕ) :
    y ≤ 2*x+(extra n b : ℤ) := by omega

end
end FastLDMI.Audit.Mass
