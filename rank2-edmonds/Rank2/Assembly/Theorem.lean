import Rank2.Assembly.Budget

/-! The two algorithms share their preprocessing, extension and initial
rank search. The Boolean is a construction-time choice. When it is false
the generated loop is empty. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial Pencil Assembly Elim

/-- Time, correctness (including a maximal minor monomial in recovery
mode), and polynomial rational height are properties of the same run. -/
def Target (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
    ∃ (q : Solver n p m) (w : ℕ),
      Assembly.Works full q w P ∧ (w:ℝ) ≤
        D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(exponent full ε))

namespace Assembly
variable {δ ε : ℝ} {n p m : ℕ}

theorem inspection (hδ : 0 < δ) :
    ∃ (G : ℕ) (V : ℝ), 0 < V ∧ ∀ m : ℕ, ∃ (f : Inspect m) (v : ℕ),
      Inspects f v G ∧ (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ) := by
  obtain ⟨G,E,hE,hg⟩ := speed_of_square (by linarith) (MM.square hδ)
  refine ⟨G,E*(4:ℝ)^(9/4+δ),by positivity,fun m => ?_⟩
  have hb : Fintype.card (Fin (side m)) ≤ 4*width m := by
    rw [Fintype.card_fin]; unfold side width; omega
  obtain ⟨f,v,hf,hv⟩ := hg (4*width m) (by unfold width; omega) _ _ hb hb
  refine ⟨f,v,hf,hv.trans_eq ?_⟩
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity),mul_assoc]

theorem size {c a : ℕ} (ha : a ≤ c) (m : ℕ) :
    Stage.Size (capacity c m) (side m) (side m) m a := by
  refine ⟨?_,?_,Nat.mul_le_mul_right _ ha⟩ <;> unfold side width <;> omega

theorem from_search (hδ : 0 < δ) (hs : Stage.Main δ) (hr : Stage.Warm δ) :
    Target (δ+δ) := by
  obtain ⟨a,A,P,hA,hq⟩ := hs
  obtain ⟨r,T,Q,hT,hu⟩ := hr
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨C,G,U,hU,hpre⟩ := pre_speed (by linarith) (MM.square (add_pos hδ hδ))
  obtain ⟨G',V,hV,hf⟩ := inspection hδ
  obtain ⟨D,hd⟩ := Extension.synthesize
  let c := 1+a+r
  obtain ⟨L,hL,hl⟩ := polylog (show 0 < c by unfold c; omega) hδ
  obtain ⟨R,hR⟩ := bits_poly P Q H C G G' c
  let E := unitC D c L A T V
  have hE : 0 < E := by unfold E unitC answerC; positivity
  let F := U+E+4
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F,R,hF,fun n p m full => ?_⟩
  let N := (extent n p m:ℝ)^(9/4+(δ+δ))
  let M := (width m:ℝ)^(exponent full (δ+δ))
  have hm : 1+(m:ℝ) ≤ extent n p m :=
    by exact_mod_cast (show 1+m ≤ extent n p m by unfold extent; omega)
  have hn : (1:ℝ) ≤ extent n p m := by linarith
  have hn' : (extent n p m:ℝ) ≤ N := by
    simpa [N] using Real.rpow_le_rpow_of_exponent_le hn (by linarith : (1:ℝ) ≤ 9/4+(δ+δ))
  have hN : 0 ≤ N := by linarith
  have hM : 0 ≤ M := by unfold M; positivity
  by_cases h₀ : n = 0 ∨ p = 0
  · refine ⟨_,_,empty R m h₀ full,?_⟩
    calc
      _ ≤ 4*N := by push_cast; linarith
      _ ≤ F*(N+M) := mul_le_mul (by unfold F; linarith) (le_add_of_nonneg_right hM) hN hF.le
  · obtain ⟨pre,t,hp,ht⟩ := hpre n p m
    obtain ⟨q,w,hq',hw⟩ := hq _ _ _ _ (size (show a ≤ c by unfold c; omega) m)
    obtain ⟨u,w',hu',hw'⟩ := hu _ _ _ _ (size (show r ≤ c by unfold c; omega) m)
    obtain ⟨f,v,hf',hv⟩ := hf m
    obtain ⟨z,hz⟩ := hd _ _ (answer full q u f)
    refine ⟨_,_,works hp hq' hu' hh hf' hz (hR n p m (by omega) (by omega)),?_⟩
    have h₁ : (t:ℝ) ≤ U*N := ht
    have h₂ : (unitW full D (capacity c m) m w w' v:ℝ) ≤ E*M :=
      unit_budget hδ hA hT hV hL (hl m) hw hw' hv full D
    have h₃ : 3 ≤ (F-U)*N := by
      exact le_trans (by norm_num : (3:ℝ) ≤ 4*1) (mul_le_mul (by unfold F; linarith)
        (by linarith) (by norm_num) (by unfold F; linarith))
    change (_ : ℝ) ≤ F*(N+M)
    push_cast
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (show E ≤ F by unfold F; linarith) hM]

end Assembly

/-- Reduction of the requested theorem to the four costed gap
reductions. No assertion here that the hypotheses have been discharged. -/
theorem assemble {ε : ℝ} (hε : 0 < ε) (batch : Stage.Batch (ε/2))
    (localStage : Stage.Local (ε/2)) (middle : Stage.Middle (ε/2))
    (warm : Stage.Warm (ε/2)) : Target ε := by
  have h := Assembly.from_search (by linarith) (Stage.main batch localStage middle) warm
  rwa [show ε/2+ε/2 = ε by ring] at h

end Rank2

