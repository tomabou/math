import Rank2.Synth.Build

/-! The sole parameter supplied to the generator is s.
Its exponent slack is 1/(s+1). A single natural number k serves as
the leading constant for work and bounds both the degree and the
coefficient for expression height. -/
set_option autoImplicit false
namespace Rank2.Synth
open Assembly BudgetInt Polynomial

noncomputable def slack (s : ℕ) : ℝ := 1/((s:ℝ)+1)

theorem slack_pos (s : ℕ) : 0 < slack s := by unfold slack; positivity

def tune (s k : ℕ) : Config := ⟨k,1,s+1,k,k⟩

theorem tune_window (s k : ℕ) : Window (tune s k) (slack s) := by
  have h := slack_pos s
  have he : ((tune s k).numerator:ℝ) / (tune s k).denominator = slack s := by
    simp [slack,tune]
  exact ⟨Nat.succ_pos _,by rw [he];linarith,he.le⟩

theorem tune_work {k c : ℕ} (s : ℕ) (h : k ≤ c) (n p m : ℕ) (full : Bool) :
    (tune s k).work n p m full ≤ (tune s c).work n p m full :=
  Nat.mul_le_mul_right _ h

theorem tune_limit {k c : ℕ} (s : ℕ) (h : k ≤ c) (n p m : ℕ) :
    (tune s k).limit n p m ≤ (tune s c).limit n p m :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (show 0 < extent n p m by unfold extent;omega) h)

theorem tune_rate (s k : ℕ) (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      (Normal.budget ((tune s k).work n p m full) m:ℝ) ≤
        D*((extent n p m:ℝ)^(9/4+slack s)+(width m:ℝ)^(exponent full (slack s))) := by
  have hk' : (0:ℝ) < (tune s k).scale := by change (0:ℝ) < k; exact_mod_cast hk
  refine ⟨16*((tune s k).scale*(2:ℝ)^(slack s+5))+3,by positivity,fun n p m full => ?_⟩
  exact Normal.rate (slack_pos _) ((tune_window s k).work hk' le_rfl n p m full).2

theorem small_slack {ε : ℝ} (he : 0 < ε) :
    ∃ s, slack s ≤ ε := by
  obtain ⟨s,hs⟩ := exists_nat_gt (1 / ε)
  have hn := (div_lt_iff₀ he).mp hs
  refine ⟨s,(div_le_iff₀ (by positivity : (0:ℝ) < s+1)).mpr ?_⟩
  linarith

end Rank2.Synth
