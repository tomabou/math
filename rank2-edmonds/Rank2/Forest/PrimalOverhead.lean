import Rank2.Forest.PrimalInstall

/-! Loading the full instance and returning the extra certificate costs
at most the previously proved overhead for a compressed instance with
N-1 formal variables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Extension Assembly

variable {n p m k c w D : ℕ} {δ : ℝ}

theorem data_le (hn : 0 < n) :
    directW m k + dataW n p m k ≤ 3*gridW (n+p+m) k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold directW dataW rectW gridW Code.matCost
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem setup_le (hn : 0 < n) :
    installW D (capacity c m) n p m w ≤
      Extension.overhead (n+p+m) (capacity c (n+p+m)) + factor D (capacity c m) * w := by
  let d := capacity c m
  let e := capacity c (n+p+m)
  let k := logarithm d
  let j := logarithm e
  have h₀ : d ≤ e := by unfold d e capacity width;gcongr;omega
  have h₁ : k ≤ j := Nat.add_le_add_right (Nat.log_mono_right h₀) _
  have h₂ : alphaW d ≤ alphaW e := by
    change d*(1+3*k+2) ≤ e*(1+3*j+2)
    gcongr
  have h₃ : cellW k ≤ cellW j := by unfold cellW Code.matCost;gcongr
  have h₄ : d*(cellW k+2) ≤ e*(cellW j+2) := by gcongr
  have h₅ : directW m k + dataW n p m k ≤ 3*gridW (n+p+m) j := by
    apply (data_le hn).trans
    unfold gridW Code.matCost
    gcongr
  change alphaW d + (4*d + (directW m k + (cellW k + (d*(cellW k+2) +
      dataW n p m k) + factor D d * w))) ≤
    alphaW e + (4*e + (cellW j + (e*(cellW j+2) + 3*gridW (n+p+m) j))) + factor D d * w
  omega

theorem size_eq (n p m : ℕ) : width (n+p+m) = extent n p m := by
  unfold width extent;omega

theorem overhead_budget {L : ℝ} (hδ : 0 < δ) (_hL : 0 < L)
    (hl : ∀ t : ℕ, (logarithm (capacity c t):ℝ)^3 ≤ L*(width t:ℝ)^δ)
    (n p m : ℕ) :
    (Extension.overhead (n+p+m) (capacity c (n+p+m)):ℝ) ≤
    (160+20*(c:ℝ))*L*(extent n p m:ℝ)^(9/4+(δ+δ)) := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (overhead_width c (n+p+m))
  push_cast at hh
  have h := hh.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (width_sq (show 2 ≤ 9/4+δ by linarith) (n+p+m))
      (by positivity)) (hl _) (by positivity) (by positivity))
  rw [← size_eq,show 9/4+(δ+δ) = 9/4+δ+δ by ring,Real.rpow_add
    (show 0 < (width (n+p+m) : ℝ) by linarith [width_one (n+p+m)])]
  exact h.trans_eq (by ring)

end Rank2.Primal

