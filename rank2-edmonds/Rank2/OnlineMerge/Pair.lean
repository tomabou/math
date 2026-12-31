import Rank2.OnlineMerge.Gather
import Rank2.Online.Stages
import Rank2.Merge.Pair
import Rank2.UniformMM.Verified

/-! Pairwise simultaneous avoidance, including the index computation and
the complete preparation of the two input charts. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Merge Online OnlineFast Polynomial Run Code
variable {B : UniformMM.Config} {k C : ℕ} {ε : ℝ}

noncomputable def fuse (B : UniformMM.Config) (k : ℕ) : Fuse :=
  fun d s u => (twins d s 2 u 3).seq (gather B k d 2 s 2 u 3 (width u))

def twinsEC (d s u : ℕ) : EC (twins d s 2 u 3) 128 16 := by emit_ec

def fuseEC (B : UniformMM.Config) (hk : 2 ≤ k) : PairEC (fuse B k) :=
  fun d s u => (((twinsEC d s u).mono (by decide) le_rfl).seq
    (gatherEC rankTwo B hk d 2 s u 3 (width u))).mono (by decide) (by decide)

theorem pairs (h : Radix k ε) (hB : UniformMM.Solves B C 1 1 1 (9/4+ε)) :
    Pair (fuse B k) ε := by
  have hε := h.pos
  obtain ⟨D,P,hD,hg⟩ := cost 2 3 h hB
  let l := 2*k+capacity 2
  refine ⟨l*width 2,4+D*(width 2:ℝ)^(1+ε),P.comp (X+Polynomial.C 3),by positivity,?_⟩
  intro d s u hd hs
  rw [Nat.mul_assoc] at hd
  obtain ⟨w,hp,hw⟩ := hg d 2 s u (width u) hd (Nat.add_le_add_left hs 1) le_rfl
  refine ⟨4+w,?_,?_⟩
  · intro K _ _ g b h z a a' hz ha ha'
    have ht (i : Fin 2) : Good g h (![a,a'] i) := by
      fin_cases i
      · exact ha
      · exact ha'
    obtain ⟨y,hy,hz',hh⟩ := hp K g b h z _ hz ht
    refine ⟨y,(seq_meets (twins_ok g z a a') hy).weaken le_rfl ?_,hz',hh 0,hh 1⟩
    rw [eval_comp,eval_add,eval_X,eval_C,Nat.zero_max]
    exact eval_mono P (by unfold width; omega)
  · have hu : (1:ℝ) ≤ width u := by exact_mod_cast (show 1 ≤ width u by unfold width; omega)
    have hs : (1:ℝ) ≤ width s := by exact_mod_cast (show 1 ≤ width s by unfold width; omega)
    have h₁ := Real.one_le_rpow hu (by linarith : 0 ≤ 1+ε)
    have h₂ := Real.one_le_rpow hs (by linarith : 0 ≤ 5/4+ε)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hw
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [hw,one_le_mul_of_one_le_of_one_le h₁ h₂]

theorem pairSpeed (hε : 0 < ε) : ∃ f, Pair f ε ∧ Nonempty (PairEC f) := by
  obtain ⟨k,hk⟩ := radix_for hε
  obtain ⟨B,C,_,hB⟩ := UniformMM.square hε
  exact ⟨_,pairs hk hB,⟨fuseEC B hk.min⟩⟩

end Rank2.OnlineMerge
