import Rank2.OnlineMerge.Gather
import Rank2.Online.Stages
import Rank2.Merge.Many
import Rank2.UniformMM.Verified

/-! Simultaneous avoidance for a list of arbitrary length. All charts
are created by one explicitly executed batch of scalar transfers. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Merge Online OnlineFast Polynomial Run Code
variable {B : UniformMM.Config} {k C : ℕ} {ε : ℝ}

noncomputable def align (B : UniformMM.Config) (k : ℕ) : Align :=
  fun d s u => (wrap d s 2 u).seq (gather B k d u s 2 0 0 (width s))

def wrapEC (d s u : ℕ) : EC (wrap d s 2 u) 128 16 := by emit_ec

def alignEC (B : UniformMM.Config) (hk : 2 ≤ k) : ManyEC (align B k) :=
  fun d s u => (((wrapEC d s u).mono (by decide) le_rfl).seq
    (gatherEC rankTwo B hk d u s 0 0 (width s))).mono (by decide) (by decide)

theorem many (h : Radix k (ε/2)) (hB : UniformMM.Solves B C 1 1 1 (9/4+ε/2)) :
    Many (align B k) ε := by
  have hε : 0 < ε := by linarith [h.pos]
  obtain ⟨D,P,hD,hg⟩ := cost 2 0 h hB
  let l := 2*k+capacity 2
  let c : ℕ := 2
  refine ⟨l,4+2*c+D,P.comp (X+Polynomial.C 1),by positivity,?_⟩
  intro d s u hd
  have hi : l*space u 0 ≤ d := by simpa [space,width] using hd
  obtain ⟨w,hp,hw⟩ := hg d u s 0 (width s) hi le_rfl (by unfold width; omega)
  refine ⟨u*(2+s*c*2+2)+w,?_,?_⟩
  · intro K _ _ g b h z a hz ha
    obtain ⟨y,hy,hz',hh⟩ := hp K g b h z _ hz (fun i => bare_good (ha i))
    refine ⟨y,(seq_meets (wrap_ok g z a) hy).weaken le_rfl ?_,hz',fun i => (hh i).1⟩
    rw [eval_comp,eval_add,eval_X,eval_C,Nat.zero_max]
    exact eval_mono P (by unfold width; omega)
  · have hu : 0 < width u := by unfold width; omega
    have hs : 0 < width s := by unfold width; omega
    have hu' : (1:ℝ) ≤ width u := by exact_mod_cast hu
    have h₁ := Real.rpow_le_rpow_of_exponent_le hu' (by linarith : 1+ε/2 ≤ 1+ε)
    have hs' : (0:ℝ) < width s := by exact_mod_cast hs
    rw [Real.mul_rpow (by positivity) (by positivity),← mul_assoc D] at hw
    have hx : (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*(width s:ℝ)^(9/4+ε) := by
      rw [mul_assoc,← Real.rpow_add hs',show 1+ε/2+(5/4+ε/2) = 9/4+ε by ring] at hw
      exact hw.trans (by gcongr)
    have h₂ := Fast.growing (by linarith : (1:ℝ) ≤ 1+ε) hu
    have h₃ := Fast.growing (by linarith : (1:ℝ) ≤ 9/4+ε) hs
    have h₄ : (u:ℝ) ≤ (width u:ℝ)^(1+ε) :=
      (show (u:ℝ) ≤ width u by exact_mod_cast (show u ≤ width u by unfold width; omega)).trans h₂
    have h₅ : (s:ℝ) ≤ (width s:ℝ)^(9/4+ε) :=
      (show (s:ℝ) ≤ width s by exact_mod_cast (show s ≤ width s by unfold width; omega)).trans h₃
    have h₆ : (1:ℝ) ≤ (width s:ℝ)^(9/4+ε) :=
      (show (1:ℝ) ≤ width s by exact_mod_cast hs).trans h₃
    push_cast
    have h₇ := mul_le_mul h₄ h₅ (by positivity) (by positivity)
    have h₈ := mul_le_mul h₄ h₆ (by positivity) (by positivity)
    linarith only [hx,h₈,mul_le_mul_of_nonneg_right h₇ (Nat.cast_nonneg (α:=ℝ) c)]

theorem manySpeed (hε : 0 < ε) : ∃ f, Many f ε ∧ Nonempty (ManyEC f) := by
  obtain ⟨k,hk⟩ := radix_for (by linarith : 0 < ε/2)
  obtain ⟨B,C,_,hB⟩ := UniformMM.square hk.pos
  exact ⟨_,many hk hB,⟨alignEC B hk.min⟩⟩

end Rank2.OnlineMerge
