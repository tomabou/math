import Rank2.Meso.Bound

/-! Successive target sizes in one intermediate band. The bandwidth parameter k varies over integers, while the rectangular product exponents stay fixed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

theorem descend (hB : 2 ≤ B) (h₀ : i ≤ j) (h₁ : j ≤ 2^l*i)
    (hs : ∀ k, i ≤ k → k ≤ j → Bridge d n p m (B*k) k c t₁ P) :
    Bridge d n p m (B*j) i ((l+1)*c) ((l+1:ℝ)*t₁) P := by
  induction l generalizing j with
  | zero =>
    have he : j = i := le_antisymm (by simpa using h₁) h₀
    subst j
    simpa using hs i le_rfl le_rfl
  | succ l ih =>
    let k := min j (2^l*i)
    have hl : i ≤ k := le_min h₀ (Nat.le_mul_of_pos_left _ (by positivity))
    have hk : k ≤ j := min_le_left ..
    have he : j ≤ B*k := by
      rw [pow_succ',Nat.mul_assoc] at h₁
      by_cases hu : j ≤ 2^l*i
      · unfold k
        rw [min_eq_left hu]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · unfold k
        rw [min_eq_right (not_le.mp hu).le]
        exact h₁.trans (Nat.mul_le_mul_right _ hB)
    have hf := (hs j h₀ le_rfl).weaken le_rfl he le_rfl le_rfl
    have hg := ih hl (min_le_right ..) (fun a ha hb => hs a ha (hb.trans hk))
    exact (hf.chain hg).weaken le_rfl le_rfl
      (by ring_nf;exact le_rfl) (by push_cast;linarith)

def depth (m : ℕ) := Nat.log 2 (width m) + 1

theorem bounded_depth (m : ℕ) : depth m + 1 ≤ 3*width m := by
  have hw : 0 < width m := by unfold width;omega
  have he := Nat.log_le_self 2 (width m)
  unfold depth
  omega

theorem halve (hB : 2 ≤ B) (hi : 0 < i) (h₀ : i ≤ j) (hj : j ≤ width m)
    (hs : ∀ k, i ≤ k → k ≤ j → Bridge d n p m (B*k) k (B*width m) t₁ P) :
    Bridge d n p m (B*j) i ((3*B)*(width m)^2) ((depth m+1:ℝ)*t₁) P := by
  have hu : j ≤ 2^(depth m)*i :=
    hj.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (width m)).le.trans
      (Nat.le_mul_of_pos_right _ hi))
  have hh := descend hB h₀ hu hs
  exact hh.weaken le_rfl le_rfl ((Nat.mul_le_mul_right _ (bounded_depth m)).trans_eq (by ring)) le_rfl

end Rank2.Meso
