import Rank2.Abstract.GaugeBound
import Rank2.Assembly.Theorem

/-! Use the full search even in a zero dimension. The gauge is supplied
only after the choice of code, and the same run carries both bounds. -/
set_option autoImplicit false
namespace Rank2.Synth
open Polynomial Pencil Assembly

theorem universal_of_search {δ : ℝ}
    (hδ : 0 < δ) (hs : Stage.Main δ) (hr : Stage.Warm δ) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      ∃ (q : Solver n p m) (w : ℕ),
        (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : Gauge K),
          InputBound g 1 a → Ranked full a (q.run (height g) a) w (P.eval (extent n p m))) ∧
        (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+(δ+δ))+(width m:ℝ)^(exponent full (δ+δ))) := by
  obtain ⟨a,A,P,hA,hq⟩ := hs
  obtain ⟨r,T,Q,hT,hu⟩ := hr
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨C,G,U,hU,hpre⟩ := pre_speed (by linarith) (MM.square (add_pos hδ hδ))
  obtain ⟨G',V,hV,hf⟩ := inspection hδ
  obtain ⟨D,hd⟩ := Extension.synthesize
  let c := 1+a+r
  obtain ⟨L,hL,hl⟩ := polylog (show 0 < c by unfold c; omega) hδ
  obtain ⟨R,hR⟩ := gauge_bound P Q H C G G' c
  let E := unitC D c L A T V
  have hE : 0 < E := by unfold E unitC answerC; positivity
  let F := U+E+3
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F,R,hF,fun n p m full => ?_⟩
  obtain ⟨pre,t,hp,ht⟩ := hpre n p m
  obtain ⟨q,w,hq',hw⟩ := hq _ _ _ _ (Assembly.size (show a ≤ c by unfold c; omega) m)
  obtain ⟨u,w',hu',hw'⟩ := hu _ _ _ _ (Assembly.size (show r ≤ c by unfold c; omega) m)
  obtain ⟨f,v,hf',hv⟩ := hf m
  obtain ⟨z,hz⟩ := hd _ _ (answer full q u f)
  refine ⟨finish pre z,t+unitW full D (capacity c m) m w w' v+3,?_,?_⟩
  · intro K _ _ x g hx
    obtain ⟨ha,hc,hb,ho⟩ := finish_ok hp hq' hu' hh hf' hz hx
    exact ⟨ha,hc,hb.trans (hR n p m),ho⟩
  · let N := (extent n p m:ℝ)^(9/4+(δ+δ))
    let M := (width m:ℝ)^(exponent full (δ+δ))
    have hn : (1:ℝ) ≤ extent n p m := by
      exact_mod_cast (show 1 ≤ extent n p m by unfold extent; omega)
    have hN : 1 ≤ N := Real.one_le_rpow hn (by positivity)
    have hM : 0 ≤ M := by unfold M; positivity
    have h₁ : (t:ℝ) ≤ U*N := ht
    have h₂ : (unitW full D (capacity c m) m w w' v:ℝ) ≤ E*M :=
      unit_budget hδ hA hT hV hL (hl m) hw hw' hv full D
    have h₃ : 3 ≤ (F-U)*N := by
      simpa only [mul_one] using
        (mul_le_mul (show 3 ≤ F-U by unfold F; linarith) hN (by norm_num) (by unfold F; linarith))
    change (_ : ℝ) ≤ F*(N+M)
    push_cast
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (show E ≤ F by unfold F; linarith) hM]

end Rank2.Synth
