import Rank2.OnlineFast.Down
import Rank2.OnlineFast.Newton
import Rank2.Fast.Multi

/-! Fast multipoint evaluation. All choices of algorithms across lengths
are obtained by fixing one radix. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Polynomial
variable {k d n : ℕ} {P : ℕ[X]} {D ε : ℝ}

noncomputable def multi (k d n : ℕ) (hn : Dyad n) : Down d n :=
  evaluate (build k d 2 n hn) (invertSeries (multiply k d n) n hn)
    (multiply k d n) (descendEval k d n hn)

def multiEC (hk : 2 ≤ k) (d n : ℕ) (hn : Dyad n) :
    EC (multi k d n hn) 512 192 := by
  let a : EC (build k d 2 n hn) 512 8 := buildEC k d 2 hk (by decide) n hn
  let b : EC (invertSeries (multiply k d n) n hn) 512 8 := seriesEC k d n hk hn.pos n hn
  let c : EC (descendEval k d n hn) 512 16 := descendEC k d hk n hn
  emit_ec [a,b,c,convRun hk]

def Multi (k : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d n : ℕ, 2*k ≤ d → ∀ hn : Dyad n, ∃ w,
      Evaluates (multi k d n hn) w P ∧ (w:ℝ) ≤ D*(n:ℝ)^(1+ε)

theorem multipoint (hk : 2 ≤ k) (hε : 0 < ε) (he : ((2*k : ℕ):ℝ) < (k:ℝ)^(1+ε/2)) :
    ∃ D P, 0 < D ∧ Multi k ε D P := by
  let s := 1+ε/2
  have hs : 1 < s := by unfold s; linarith
  obtain ⟨D,P,hD,hf⟩ := family hk (show 0 < ε/2 by linarith) he
  obtain ⟨U,hU,hp⟩ := growth hs hD (by decide : 0 < 2)
  obtain ⟨V,hV,hv⟩ := scales hs hD hU
  obtain ⟨Q,hQ⟩ := eval_poly_bound P
  obtain ⟨L,hL,hl⟩ := absorption (show 0 < 45+U+3*D+V by positivity)
    (show s < 1+ε by unfold s; linarith)
  refine ⟨L,Q,hL,fun d n hd hn => ?_⟩
  have hp' := hp hf hd
  obtain ⟨w,hq,hw⟩ := hf d n hd hn.pos
  obtain ⟨u,hr,hu⟩ := hp' n hn
  obtain ⟨v,hl',hv'⟩ := hv hf hd hp' n hn
  obtain ⟨t,ht⟩ := show Dyad n from hn
  have hi := series_ok hq ht.symm.le hn ht.symm
  refine ⟨_,evaluate_ok hr hi hq hl' ht.symm (hQ n),?_⟩
  have hw' : (w:ℝ) ≤ D*(n:ℝ)^s := hw
  refine (Nat.cast_le.mpr (eval_upper n u w t v)).trans ?_
  push_cast
  refine le_trans ?_ (hl n t ht.symm)
  exact mul_le_mul_of_nonneg_right (by
    linarith only [growing hs.le hn.pos,hu,hw',hv']) (by positivity)

end Rank2.OnlineFast
