import GMP.Outer.Params

/-!
# A second cap for J3

The original length thresholds and integer bisection are retained.
At a J3 length the smaller of that quota and floor(n/ℓ²) is used.
The latter pays for an additional ℓ² operations per successful level.
-/

namespace GMP.Capped

open GMP.Time

def third (n ℓ : ℕ) := (Outer.params n ℓ).2.2.1 = 2

instance (n ℓ : ℕ) : Decidable (third n ℓ) := inferInstanceAs (Decidable (_ = (2 : ℕ)))

def limit (n ℓ : ℕ) :=
  if third n ℓ then min (Policy.limit n ℓ) (n / ℓ^2) else Policy.limit n ℓ

def cap (n k : ℕ) := limit n (Driver.dist k)

def params (n ℓ : ℕ) : Outer.Params := (ℓ,limit n ℓ,(Outer.params n ℓ).2.2)

noncomputable def j3Cap (n ℓ : ℕ) := min (Time.cap n ℓ (2/5)) (nearCap n ℓ)

variable {n ℓ k : ℕ}

theorem limit_le (n ℓ : ℕ) : limit n ℓ ≤ Policy.limit n ℓ := by
  unfold limit
  split
  · exact min_le_left _ _
  exact le_rfl

theorem limit_pos (hl : 0 < ℓ) (hx : ℓ ≤ Nat.sqrt n) : 0 < limit n ℓ := by
  have hi : ℓ^2 ≤ n := (Nat.pow_le_pow_left hx _).trans (Nat.sqrt_le' _)
  have pos : 0 < n/ℓ^2 := Nat.div_pos hi (by positivity)
  unfold limit
  split
  · exact lt_min (Policy.limit_pos _ _) pos
  exact Policy.limit_pos _ _

theorem cap_pos (hx : Driver.dist k ≤ Nat.sqrt n) : 0 < cap n k :=
  limit_pos (Nat.succ_pos _) hx

theorem third_iff (hn : 0 < n) :
    third n ℓ ↔ scale n (3/13) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ scale n cutoff := by
  have le := scale_mono hn (show (1:ℝ)/8 ≤ 3/13 by norm_num)
  simp only [third,Outer.params,Policy.first_test,Policy.second_test,Policy.third_test]
  split_ifs <;> simp <;> grind

theorem h1 (hn : 0 < n) (h : (ℓ : ℝ) ≤ scale n (1/8)) :
    Policy.factor n ℓ = ℓ ∧ limit n ℓ = n+1 := by
  have le := h.trans (scale_mono hn (show (1:ℝ)/8 ≤ 3/13 by norm_num))
  rw [limit,ite_eq_right (fun x => le.not_gt ((third_iff hn).mp x).1)]
  exact Policy.h1 hn h

theorem j2 (hn : 0 < n) (hl : 0 < ℓ)
    (a : scale n (1/8) < (ℓ : ℝ)) (b : (ℓ : ℝ) ≤ scale n (3/13)) :
    Policy.factor n ℓ = ℓ ∧ limit n ℓ = Time.cap n ℓ (1/2) := by
  rw [limit,ite_eq_right (fun x => b.not_gt ((third_iff hn).mp x).1)]
  exact Policy.j2 hn hl a b

theorem j3 (hn : 0 < n) (hl : 0 < ℓ)
    (a : scale n (3/13) < (ℓ : ℝ)) (b : (ℓ : ℝ) ≤ scale n cutoff) :
    Policy.factor n ℓ = 1 ∧ limit n ℓ = j3Cap n ℓ := by
  obtain ⟨eq,quota⟩ := Policy.j3 hn hl a b
  rw [limit,ite_eq_left ((third_iff hn).mpr ⟨a,b⟩),quota]
  exact ⟨eq,rfl⟩

theorem near (hn : 0 < n) (hl : 0 < ℓ)
    (a : scale n cutoff < (ℓ : ℝ)) (b : (ℓ : ℝ) ≤ Real.sqrt n) :
    Policy.factor n ℓ = 1 ∧ limit n ℓ = nearCap n ℓ := by
  rw [limit,ite_eq_right (fun x => a.not_ge ((third_iff hn).mp x).2)]
  exact Policy.near hn hl a b

theorem j3_le_quota (n ℓ : ℕ) : j3Cap n ℓ ≤ Time.cap n ℓ (2/5) := min_le_left _ _

theorem j3_square (n ℓ : ℕ) : j3Cap n ℓ * ℓ^2 ≤ n :=
  (Nat.mul_le_mul_right _ (show j3Cap n ℓ ≤ n/ℓ^2 from min_le_right _ _)).trans
    (Nat.div_mul_le_self _ _)

end GMP.Capped
