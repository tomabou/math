import Rank2.OnlineAssets.Kernels

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {R : UniformMM.Config}

variable {A₀ : ℝ}
open Inner

theorem jobs (hε : 0 < ε) {u : OnlineInner.Plan} (hd : OnlineInner.Tells u ε)
    (hc : OnlineInner.Shows u ε) (h₃ : Linear R a A₀ ε) (hA : 0 < A₀) :
    ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ,
      l*width m^2 ≤ d → Inner.Uniform (catalogue R u d m) D ε P := by
  obtain ⟨l,B,P,hB,h₁⟩ := hd
  obtain ⟨j,C,Q,hC,h₂⟩ := hc
  obtain ⟨H,hH⟩ := inner_height a a P Q
  let D := B+1000+(C+20*(A₀*(2:ℝ)^(9/4+ε)))
  have hv : 0 < C+20*(A₀*(2:ℝ)^(9/4+ε)) := by positivity
  refine ⟨l+j,D,H,by unfold D; positivity,?_⟩
  intro d m hdm k hk
  have hm := Nat.pow_le_pow_left (show width k ≤ width m by unfold width; omega) 2
  obtain ⟨n,hq,hn⟩ := h₁ d k ((Nat.mul_le_mul (Nat.le_add_right ..) hm).trans hdm)
  obtain ⟨t,hr,ht⟩ := h₂ d k ((Nat.mul_le_mul (Nat.le_add_left ..) hm).trans hdm)
  obtain ⟨W,hp,hw⟩ := h₃ k k (side k) (side k) Unit
    (by unfold side width; omega) le_rfl
    (by simp [Line,side,width]; omega) (by simp [Palette.East,Line,side,width]; omega)
  refine ⟨?_,?_⟩
  · intro w v c h
    have hh := cost_up hε hB (E := D) (by unfold D; linarith) hn
    refine ⟨n,P,hq,(exam_cost ..).trans ?_,(Nat.le_add_right ..).trans (hH ..)⟩
    unfold fee
    omega
  · intro w c h
    have hh := work_up hA (E := D) (by unfold D; linarith) ht hw
    refine ⟨_,_,_,_,_,_,_,hp,hr,(search_cost ..).trans ?_,
      (Nat.le_add_left ..).trans (hH ..)⟩
    unfold buildFee
    omega

end Rank2.OnlineAssets

