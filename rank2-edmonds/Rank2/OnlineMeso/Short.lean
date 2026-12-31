import Rank2.OnlineMeso.Schedule
import Rank2.OnlineMeso.Amplify

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}
open Reset Forest.Stripe
variable {j₀ : ℕ → ℕ}


namespace Short
variable (s : Bank Q C G 1 U)

noncomputable def source (f : Short) (j : ℕ → ℕ) : Plan :=
  fun d n p m => laps (Reset.once s (f d n p m)) (j m)

def online (f : Guard Short) (j : Guard (ℕ → ℕ)) (e : ShortEC f.spec l c) (step : Counter j.spec) :
    OnSize (source s f.spec j.spec) l (price c+32) 38 := by
  intro d n p m h
  refine EC.mono (EC.prepareEq (c:=meter (price c) m) (a:=5)
    (fun _ => step.get m) (step.valid m).1 (step.valid m).2.1 (step.valid m).2.2
    ?_ (laps_floor (once_floor s _) (step.positive m))) ?_ le_rfl
  · intro b hb
    exact (lapsRun s (c:=c) (e d n p m h) b).adjust (by subst b;rfl)
  simpa only [meter,Nat.zero_mul,Nat.add_zero] using slack (price c) 0 32 m

theorem valid {f : Short} (hε : 0 < ε) (h : ShortRated f l ε)
    (hj : ∀ m, j₀ m ≤ 2 * width m)
    (hg : ∀ m, (j₀ m:ℝ) ≤ 2*(width m:ℝ)^γ) (he : 5/2+ε+γ ≤ X) :
    Rated (restrict (source s f j₀) l) j₀ (fun _ => 0) X := by
  obtain ⟨D,P,hD,hq⟩ := h
  obtain ⟨H,hH⟩ := reset_polynomial G Q P
  have hF := fee_pos Q hD
  refine ⟨l,2*fee Q D,Meso.peak 2 H,by positivity,?_⟩
  intro d n p m hu
  obtain ⟨w,hq,hw⟩ := hq d n p m hu
  obtain ⟨t,hr,ht⟩ := laps_ok (once_ok s hq hH hu.1 hu.2.1) (j₀ m)
  have hi := (hj m).trans (Nat.mul_le_mul_left 2
    (show width m ≤ (width m)^2 by rw [sq];exact Nat.le_mul_of_pos_right _ (by unfold width;omega)))
  rw [restricted hu]
  refine ⟨t,hr.done hi,ht.trans ?_⟩
  have hh := mul_le_mul (hg m) (small_fee Q hε hw)
    (Nat.cast_nonneg _) (by positivity)
  have hl := Real.rpow_le_rpow_of_exponent_le (Scale.pos m) he
  rw [Real.rpow_add (show 0 < (width m:ℝ) by unfold width;positivity)] at hl
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hl hF.le])

end Short

end Rank2.OnlineMeso
