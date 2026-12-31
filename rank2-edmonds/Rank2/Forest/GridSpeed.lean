import Rank2.Forest.GridInstall
import Rank2.Forest.PrimalSpeed

/-! A subcubic algorithm that returns the actual maximizing point on
any fixed triple 0,1,α. In the longer version the support is also
inclusion-minimal among supports of the full symbolic rank. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Assembly Extension Pencil Polynomial Run Code Primal

variable {n p m : ℕ}

def emptyProgram (n p m : ℕ) : Program n p m :=
  .seq .fst ((emptyProc n p m).seq (.pair .fst (.seq .fst (.seq .snd .fst))))

theorem empty_run {K : Type} [Field K] [DecidableEq K] (g : Gauge K)
    (a : Data n p m K) (α : K) :
    Meets ((emptyProgram n p m).run (height g) (a,α)) (emptyReport n p m,fun _ => false)
      (20*extent n p m) 2 := by
  have he : Meets ((.fst : Code (Query n p m) _).run (height g) (a,α)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((.pair .fst (.seq .fst (.seq .snd .fst)) :
      Code (Solution n p m 1) _).run (height g)
      (emptyReport n p m,cells 1 (0 : Fin m → K))) (emptyReport n p m,fun _ => false) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (seq_meets he (seq_meets (empty_ok g a) hv)).weaken (by omega) (by decide)

theorem empty_valid {K : Type} [Field K] (full : Bool) (he : n = 0 ∨ p = 0)
    (a : Data n p m K) (α : K) : Valid full a α (emptyReport n p m,fun _ => false) := by
  have hx : decode α (emptyReport n p m,fun _ => false) = 0 := by
    funext i
    simp [decode,emptyReport]
  rw [Valid,hx];exact empty_realizes full he a

theorem empty_works (full : Bool) (he : n = 0 ∨ p = 0) (P : ℕ[X]) (hP : ∀ x, 2 ≤ P.eval x) :
    Triple.Works full (emptyProgram n p m) (20*extent n p m) P := by
  constructor
  · intro K _ _ a α _
    have h := empty_run none a α
    exact ⟨h.1.symm ▸ empty_valid full he a α,h.2.1⟩
  · intro a α _
    have h := empty_run rational a α
    exact ⟨h.1.symm ▸ empty_valid full he a α,h.2.1,h.2.2.trans (hP _)⟩

theorem from_stage {δ : ℝ} {full : Bool}
    (hδ : 0 < δ) (hs : Stage.Main δ) (hr : Stage.Warm δ)
    (ha : Triple.After full δ) : Triple.Speed full (δ+δ) := by
  obtain ⟨Z,J',hZ,hpost⟩ := ha
  obtain ⟨a,A,P,hA,hq⟩ := hs
  obtain ⟨r,B,Q,hB,hu⟩ := hr
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨C,G,U,hU,hpre⟩ := pre_speed (by linarith) (MM.square hδ)
  obtain ⟨G',V,hV,hf⟩ := inspection hδ
  obtain ⟨E,F,J,hJ,hT⟩ := Primal.tools (by linarith) (MM.square hδ)
  obtain ⟨D,hD⟩ := available
  let c := 1+a+r
  obtain ⟨L,hL,hl⟩ := polylog (show 0 < c by unfold c; omega) hδ
  obtain ⟨R,hR₀,hR⟩ := Primal.bits_poly_of_le P Q H J' C G G' E F c
  let W := workC U A B V J + Z
  have hW : 0 < W := by unfold W workC answerC; positivity
  let X := bound c D L W
  have hX : 0 < X := by unfold X bound; positivity
  refine ⟨20+X,R,by positivity,fun n p m => ?_⟩
  by_cases h₀ : n = 0 ∨ p = 0
  · refine ⟨_,_,Triple.empty_works full h₀ R hR₀,?_⟩
    have hn : (1:ℝ) ≤ extent n p m := by
      exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
    have hn' : (extent n p m:ℝ) ≤ (extent n p m:ℝ)^(9/4+(δ+δ)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn (by linarith : (1:ℝ) ≤ 9/4+(δ+δ))
    push_cast
    exact mul_le_mul (by linarith) (hn'.trans (le_add_of_nonneg_right (by positivity)))
      (by positivity) (by positivity)
  · obtain ⟨pre,t,hp,ht⟩ := hpre n p m
    obtain ⟨q,w,hq',hw⟩ := hq _ _ _ _ (size (show a ≤ c by unfold c; omega) m)
    obtain ⟨u,w',hu',hw'⟩ := hu _ _ _ _ (size (show r ≤ c by unfold c; omega) m)
    obtain ⟨f,v,hf',hv⟩ := hf m
    obtain ⟨T,i,j,hT',hj⟩ := hT n p m
    obtain ⟨b,k,hb,hk⟩ := hpost n p m
    have how := Triple.append (work_ok full hp hq' hu' hh hf' hT') hb
    obtain ⟨p',hp'⟩ := Triple.synthesis hD how (hR n p m (by omega) (by omega))
    have hwk : ((workW full n p m t w w' v i j + k : ℕ):ℝ) ≤
        W*((extent n p m:ℝ)^(9/4+δ)+(width m:ℝ)^(exponent full δ)) := by
      rw [Nat.cast_add,show W = workC U A B V J + Z by rfl,add_mul]
      exact add_le_add (work_budget full hδ hU hA hB hV hJ ht hw hw' hv hj) hk
    refine ⟨p',_,hp',?_⟩
    exact (install_budget full hδ hL hW hl (by omega) hwk D).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))

theorem speed (full : Bool) {ε : ℝ} (hε : 0 < ε) : Triple.Speed full ε := by
  have h := prime_transfers (fun _ h => Prime.speed_all h)
  have hw : ∀ δ : ℝ, 0 < δ → Stage.Warm δ := fun _ hδ => Meso.warm hδ (h.small _ hδ)
  have ht := hw _ (by norm_num : (0:ℝ) < 1/2)
  have hδ := half_pos hε
  have hM := Meso.middle hδ (h.small _ hδ) (h.medium _ (half_pos hδ))
  have hL := pivotLocal hδ (fun _ h' => Local.Improve.speed h' h.stationary ht)
  have hS := Stage.main (first_stage ht hδ.le) hL hM
  have hfinal := Triple.from_stage hδ hS (hw _ hδ) (after full hδ)
  rwa [show ε/2+ε/2 = ε by ring] at hfinal


end Rank2.Triple
