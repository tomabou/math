import Rank2.OnlineExtension.Absorb
import Rank2.OnlineExtension.Kernel
import Rank2.OnlineMeso.Overall

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

theorem inspection (hδ : 0 < δ) :
    ∃ (B : UniformMM.Config) (G : ℕ) (V : ℝ), 0 < V ∧ ∀ m, ∃ v,
      Inspects (checkPlan B m) v G ∧ (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ) := by
  obtain ⟨B,G,_,hg⟩ := UniformMM.square hδ
  obtain ⟨E,hE,hd⟩ := UniformElim.of_square (by linarith) hg
  refine ⟨B,G,(3*E+99)*(4:ℝ)^(9/4+δ),by positivity,fun m => ?_⟩
  have hb : Fintype.card (Fin (side m)) ≤ 4*width m := by
    rw [Fintype.card_fin]; unfold side width; omega
  obtain ⟨v,hf,hv⟩ := Ordinal.inverse_speed hd (by unfold width;omega) (by linarith) hb hb
  refine ⟨v,hf,hv.trans_eq ?_⟩
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity),mul_assoc]

/-- Bounds for the actual two pieces of costed source code implemented
by this kernel and for its rank inspection. They use the very alphabet
size passed by the engine. All constants precede the dimension. -/
def Kernel.StepBounds (k : Kernel) (δ A T V : ℝ) (P Q : ℕ[X]) (G : ℕ) : Prop :=
  ∀ m, ∃ w t v,
      Stage.Achieves (k.search m) (2*m) 0 w P ∧ (w:ℝ) ≤ A*(width m:ℝ)^(599/200+δ) ∧
      Stage.Achieves (k.retry m) 2 0 t Q ∧ (t:ℝ) ≤ T*(width m:ℝ)^(5/2+δ) ∧
      Inspects (checkPlan k.rank m) v G ∧ (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ)

def Kernel.Checks (k : Kernel) (δ : ℝ) : Prop :=
  ∃ (A T V : ℝ) (P Q : ℕ[X]) (G : ℕ), 0 < A ∧ 0 < T ∧ 0 < V ∧
    k.StepBounds δ A T V P Q G

theorem prepare (h : OnlineMeso.AllPhases) (hδ : 0 < δ) :
    ∃ (k : Kernel) (D : ℝ) (R : ℕ[X]), 0 < k.l ∧ 0 < D ∧ k.Checks δ ∧
      Rated k.run (δ+δ) D R := by
  obtain ⟨q,c,b,⟨l,A,P,hA,hq⟩,⟨eq⟩⟩ := OnlineMeso.overall h hδ
  obtain ⟨s,u,a,⟨r,T,Q,hT,hs⟩,⟨es⟩⟩ := OnlineMeso.warm hδ (h _ (half_pos hδ)).1
  obtain ⟨B,G,V,hV,hv⟩ := inspection hδ
  have hc : 0 < answerC A T V := by unfold answerC;positivity
  let N := 1+l+r
  let k : Kernel := ⟨N,c,u,a,b,Guard.wrap q,Guard.wrap s,
    by rw [Guard.spec_wrap];exact eq,by rw [Guard.spec_wrap];exact es,B⟩
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨R,hR⟩ := heights P Q H N G
  obtain ⟨D,hD,hd⟩ := paid_bound hδ hc N c u a b
  have schedule : k.StepBounds δ A T V P Q G := by
    intro m
    obtain ⟨w,h₁,hw⟩ := hq _ _ _ _ (Assembly.size (show l ≤ N by unfold N;omega) m)
    obtain ⟨t,h₂,ht⟩ := hs _ _ _ _ (Assembly.size (show r ≤ N by unfold N;omega) m)
    obtain ⟨v,h₃,hu⟩ := hv m
    refine ⟨w,t,v,?_,hw,?_,ht,h₃,hu⟩
    · simp only [Kernel.search,k,Guard.spec_wrap];exact h₁
    · simp only [Kernel.retry,k,Guard.spec_wrap];exact h₂
  refine ⟨k,D,R,by change 0 < N;unfold N;omega,hD,
    ⟨A,T,V,P,Q,G,hA,hT,hV,schedule⟩,fun full m => ?_⟩
  obtain ⟨w,t,v,h₁,hw,h₂,ht,h₃,hu⟩ := schedule m
  exact ⟨_,k.solves full h₁ h₂ hh h₃ (hR m),
    hd full m _ (answer_budget hδ hA hT hV hw ht hu full)⟩

/-- A single uniform rank and recovery solver, given an input grid.
All table conversions, control and inspection work is included. -/
theorem ready (h : OnlineMeso.AllPhases) (hε : 0 < ε) :
    ∃ (c : ℕ) (f : Family c) (D : ℝ) (P : ℕ[X]), 0 < c ∧ 0 < D ∧ Rated f ε D P := by
  obtain ⟨k,D,R,hl,hD,_,hk⟩ := prepare h (half_pos hε)
  rw [add_halves] at hk
  exact ⟨_,_,_,_,hl,hD,hk⟩

end Rank2.OnlineExtension
