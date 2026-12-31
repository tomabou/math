import Rank2.OnlineAssets.Kernels

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {R : UniformMM.Config}

variable {A₀ : ℝ} {v : OnlineMerge.Fuse}

theorem build (hε : 0 < ε) (hp : OnlineMerge.Pair v ε)
    (hj : Linear R c A₀ ε) (hA : 0 < A₀) :
    ∃ (l : ℕ) (D : ℝ) (P Q : ℕ[X]), 0 < D ∧
    ∀ (d m p M U : ℕ),
      Fintype.card (East m (Channel p)) ≤ M → l*width U ≤ d →
      Built (makeEngine R v d m p M) M U ε D P Q := by
  obtain ⟨P,hP⟩ := jump_height c c
  obtain ⟨l,B,Q,hB,hq⟩ := hp
  let F := A₀ * (2:ℝ)^(5/4+ε)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨l,F+B,P,Q,by positivity,?_⟩
  intro d m p M U hM hd
  constructor
  · simp only [East,Line,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hM
    omega
  · intro s hs h
    obtain ⟨w,ht,hv⟩ := hj m s M (2*width s) (Channel p)
      (by unfold width; omega) hs (by
      simp only [Line,Fintype.card_prod,Fintype.card_fin,width]
      omega) hM
    refine ⟨_,_,_,ht,work_of_scaled (u := 0) hε hF (by linarith) (Nat.zero_le _) ?_,
      hP h M _ hs⟩
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Nat.cast_ofNat] at hv
    rw [show width 0 = 1 by rfl,Nat.cast_one,Real.one_rpow,mul_one]
    unfold F
    linarith only [hv]
  · intro s u hs hu
    obtain ⟨t,ha,hb⟩ := hq d s u
      ((Nat.mul_le_mul_left _ (show width u ≤ width U by unfold width; omega)).trans hd) hs
    refine ⟨t,ha,work_of_scaled hε hB (by linarith) hu ?_⟩
    rw [Real.rpow_add (by have := width_low u; linarith : 0 < (width u:ℝ)),
      Real.rpow_one,← mul_assoc B] at hb
    exact hb

end Rank2.OnlineAssets

