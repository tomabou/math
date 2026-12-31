import Rank2.OnlineMerge.Kit
import Rank2.UniformElim.Speed

/-! A rectangular cost bound for the actual four procedures used by
the merge. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Merge Polynomial
variable {B : UniformMM.Config} {D ε : ℝ} {P : ℕ[X]} {c r C : ℕ}

def Service (B : UniformMM.Config) (c r : ℕ) (D e : ℝ) (P : ℕ[X]) :=
  ∀ (s u N M : ℕ), 0 < N → N ≤ M → Fintype.card (Block s c) ≤ N →
    Fintype.card (Slot u r) ≤ M → ∃ w : ℕ, (w:ℝ) ≤ D*M*(N:ℝ)^e ∧
      Moves (kit B s c u r N M) w M P

theorem Service.forget (h : Service B c r D ε P) : Family c r D ε P := by
  intro s u n m hn hnm ht hj
  obtain ⟨w,hw,hp⟩ := h s u n m hn hnm ht hj
  exact ⟨_,w,hw,hp⟩

theorem kits (c r : ℕ) (hε : 0 < ε) (hs : UniformMM.Solves B C 1 1 1 (9/4+ε)) :
    ∃ D P, 0 < D ∧ Service B c r D (5/4+ε) P := by
  have hf : UniformMM.Solves B C 1 1 1 (5/4+ε+1) := by
    rw [show 5/4+ε+1 = 9/4+ε by ring];exact hs
  obtain ⟨L,hL,hg⟩ := UniformElim.of_square (by linarith) hs
  let D : ℝ := 2*(3*C+99)+120
  let V := 3*L+99
  have hD : 0 < D := by unfold D;positivity
  have hV : 0 < V := by unfold V;positivity
  obtain ⟨P,hP⟩ := kit_height C C
  refine ⟨270+20*(D+D+V),P,by positivity,?_⟩
  intro s u N M hn hnm ht hj
  obtain ⟨w,ha,_,hw⟩ := Online.Ordinal.skinny (by linarith) hf hn hnm (ht.trans hnm) ht ht
  obtain ⟨v,hb,hd,hv⟩ := Online.Ordinal.skinny (by linarith) hf hn hnm hj ht ht
  obtain ⟨t,he,hv'⟩ := Online.Ordinal.inverse_speed hg hn (by linarith) ht ht
  let p := kit B s c u r N M
  have hp : Works p N M (C*N) (C*(4*N)) (w+v+t) := by
    refine ⟨hn,hnm,ht,hj,ha.weaken (by omega) le_rfl,hd.weaken (by omega) le_rfl,
      hb.weaken (by omega) le_rfl,?_⟩
    intro K _ _ g h A hA
    obtain ⟨l,Q,hq,hl⟩ := he K g h A hA
    exact ⟨l,Q,hq.weaken (by omega) le_rfl,hl⟩
  refine ⟨270*(M*N)+20*(w+v+t),?_,fun K _ _ g h a y ha hy hl =>
    (rebase_ok hp ha hy hl).weaken le_rfl (hP h M N hnm)⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (Fast.growing (by linarith : (1:ℝ) ≤ 5/4+ε) hn) (Nat.cast_nonneg (α:=ℝ) M)
  have h₂ : (t:ℝ) ≤ V*M*(N:ℝ)^(5/4+ε) := by
    rw [show 9/4+ε = 1+(5/4+ε) by ring,Real.rpow_add (by positivity),Real.rpow_one,
      ← mul_assoc] at hv'
    exact hv'.trans (by gcongr)
  change (w:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε) at hw
  change (v:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε) at hv
  push_cast
  linarith only [h₁,h₂,hw,hv]

end Rank2.OnlineMerge
