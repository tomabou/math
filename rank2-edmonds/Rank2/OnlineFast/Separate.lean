import Rank2.OnlineFast.AvoidBound
import Rank2.Auto.Round
import Rank2.Fast.Separation

/-! Costed extraction of a separating vector by processing the columns
in their ordinal order. Each update pays for its successor. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Polynomial
variable {k d u v c : ℕ} {ε : ℝ}

noncomputable def separate (k d u v : ℕ) : Separate d u v :=
  Rows.init (avoidRows k d u 1) v

theorem touched (q : Avoid d u 1) (j : Fin v) : AtLeast (Rows.advance q j) 1 := by
  intro K _ _ h x
  simp only [Rows.advance,Rows.fill,Code.run,Run.bind_work,Run.step,Run.pure]
  omega

set_option maxRecDepth 4096 in
def advanceEC (hk : 2 ≤ k) (d u : ℕ) (j : Fin v) :
    EC (Rows.advance (avoidRows k d u 1) j) 1024 640 := by
  emit_ec [avoidEC hk]

def separateEC (hk : 2 ≤ k) (d u v : ℕ) : EC (separate k d u v) 2048 32 := by
  let e : EC (Code.loop (Rows.advance (avoidRows k d u 1)) (List.finRange v)) 2048 1 :=
    EC.loopRun (advanceEC hk d u) (touched _) (by decide)
  emit_ec [e]

def avoidRun (hk : 2 ≤ k) (d n m : ℕ) (hc : 1024 ≤ c) :
    EC (avoidRows k d n m) c 512 := (avoidEC hk d n m).mono hc le_rfl

def separateRun (hk : 2 ≤ k) (d u v : ℕ) (hc : 2048 ≤ c) :
    EC (separate k d u v) c 32 := (separateEC hk d u v).mono hc le_rfl

def Separation (k : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d u v : ℕ, (2*k+allowance 1)*width u ≤ d → ∃ w,
    Separates (separate k d u v) w P ∧ (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*width v

theorem separation (h : Radix k ε) :
    ∃ D P, 0 < D ∧ Separation k ε D P := by
  have hε := h.pos
  obtain ⟨D,P,hD,hp⟩ := avoidance 1 h
  obtain ⟨Q,hQ⟩ := Rows.row_bits P
  refine ⟨32+D,Q,by positivity,fun d u v hd => ?_⟩
  obtain ⟨w,hq,hw⟩ := hp d u hd
  refine ⟨_,Rows.init_ok hq v (hQ u v),?_⟩
  let M := (width u:ℝ)^(1+ε)
  have hu : 1+(u:ℝ) ≤ M := by
    have he := growing (show 1 ≤ 1+ε by linarith) (show 0 < width u by unfold width; omega)
    exact le_trans (by simp [width]) he
  have h₁ : 3*(u:ℝ) ≤ (32+D)*M := by
    have hM : 0 ≤ M := by linarith
    linarith [mul_nonneg hD.le hM]
  have h₂ : 3 + (24*(u:ℝ)+w+2) ≤ (32+D)*M := by
    change (w:ℝ) ≤ D*M at hw
    linarith
  unfold Rows.work
  rw [show width v = 1+v by rfl]
  push_cast
  change _ ≤ (32+D)*M*(1+v)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) v)]

end Rank2.OnlineFast


