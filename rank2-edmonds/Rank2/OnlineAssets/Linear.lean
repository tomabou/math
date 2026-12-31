import Rank2.Forest.Hardware
import Rank2.OnlineMatrix.Skinny
import Rank2.UniformElim.Speed
import Rank2.UniformMM.Verified

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {R : UniformMM.Config}

noncomputable def tools (R : UniformMM.Config) (m k M N : ℕ) (J : Type)
    [Fintype J] [Address J] [Numbered J] : Tool m k J :=
  ⟨vertical R N M (Line k) (Line k) (Line k),
    vertical R N M (Line m) (Line k) (Line k),
    horizontal R N M (East m J) (Line k) (Line k),
    inverse R N (Line k) (Line k)⟩

def Linear (R : UniformMM.Config) (c : ℕ) (D ε : ℝ) :=
  ∀ (m s M N : ℕ) (J : Type) [Fintype J] [Address J] [Numbered J], 0 < N → N ≤ M →
    Fintype.card (Line s) ≤ N → Fintype.card (East m J) ≤ M →
      ∃ (w : ℕ), Works (tools R m s M N J) M N w (c*N) (c*(4*N)) ∧
        (w:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε)

theorem linear (hε : 0 < ε) :
    ∃ (R : UniformMM.Config) (c : ℕ) (D : ℝ), 0 < D ∧ Linear R c D ε := by
  obtain ⟨R,C,_,hsq⟩ := UniformMM.square hε
  obtain ⟨Y,hY,hg⟩ := UniformElim.of_square (by linarith) hsq
  have hs : UniformMM.Solves R C 1 1 1 (5/4+ε+1) := by
    rw [show (5:ℝ)/4+ε+1=9/4+ε by ring];exact hsq
  let D := 2*(3*(C:ℝ)+99)+120
  let V := 3*Y+99
  refine ⟨R,C,D+D+D+V,by unfold D V;positivity,?_⟩
  intro m s M N J _ _ _ hn hl he ht
  have h : Fintype.card (Line m) ≤ M := by
    unfold East at ht
    rw [Fintype.card_sum] at ht
    omega
  have hr : (1:ℝ) ≤ 5/4+ε := by linarith
  obtain ⟨v,ha,_,h₁⟩ := skinny hr hs hn hl (he.trans hl) he he
  obtain ⟨w,hb,_,h₂⟩ := skinny hr hs hn hl h he he
  obtain ⟨u,_,ht',h₃⟩ := skinny hr hs hn hl ht he he
  obtain ⟨r,hq,h₄⟩ := inverse_speed hg hn (by linarith) he he
  refine ⟨v+w+u+r,⟨hn,hl,he,h,ht,ha.weaken (by omega) le_rfl,
    hb.weaken (by omega) le_rfl,ht'.weaken (by omega) le_rfl,?_⟩,?_⟩
  · intro K _ _ g h A hA
    obtain ⟨k,Z,hy,hh⟩ := hq K g h A hA
    exact ⟨k,Z,hy.weaken (by omega) le_rfl,hh⟩
  · have hv : (r:ℝ) ≤ V*M*(N:ℝ)^(5/4+ε) := by
      rw [show 9/4+ε = 1+(5/4+ε) by ring,Real.rpow_add (by positivity),Real.rpow_one,
        ← mul_assoc] at h₄
      unfold V
      exact h₄.trans (by gcongr)
    push_cast
    unfold D
    linarith only [h₁,h₂,h₃,hv]

end Rank2.OnlineAssets

