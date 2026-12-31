import Rank2.Forest.PrimalEmpty
import Rank2.Forest.PrimalFinite
import Rank2.Forest.PrimalPeak
import Rank2.Forest.PrimalBudget
import Rank2.Forest.PrimalTools
import Rank2.Forest.Verified

/-!
# Primal recovery in the same asymptotic budget

The output includes the rank, the support of the point, the row
and column masks of a nonzero minor of that size, and a single point
attaining the rank on that minor. The point is read directly in
characteristic zero. Over small fields a simultaneous eigenvalue
description is returned, without a factoring primitive. The longer
version makes the support inclusion-minimal by deletion.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Assembly Extension Pencil

def price (full : Bool) : ℝ := if full then 7/2 else 599/200

def Compact (S : ResultLaw) (β ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : Polynomial ℕ), 0 < c ∧ 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (k : ℕ) (q : Proc n p m k) (w : ℕ),
      0 < k ∧ k ≤ logarithm (capacity c m) ∧ S.Works q w P ∧
      (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(β+ε))

theorem Compact.speed {S : ResultLaw} {β ε : ℝ} (h : Compact S β ε) : S.Speed β ε := by
  obtain ⟨_,D,P,_,hD,h⟩ := h
  refine ⟨D,P,hD,fun n p m => ?_⟩
  obtain ⟨k,q,w,hk,_,hq,hw⟩ := h n p m
  exact ⟨k,hk,q,w,hq,hw⟩

theorem from_stage {δ : ℝ} {S : ResultLaw} {full : Bool}
    (hδ : 0 < δ) (hs : Stage.Main δ) (hr : Stage.Warm δ) (hS : S.Empty)
    (ha : After full S δ) : Compact S (price full) (δ+δ) := by
  obtain ⟨Z,J',hZ,hpost⟩ := ha
  obtain ⟨a,A,P,hA,hq⟩ := hs
  obtain ⟨r,B,Q,hB,hu⟩ := hr
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨C,G,U,hU,hpre⟩ := pre_speed (by linarith) (MM.square hδ)
  obtain ⟨G',V,hV,hf⟩ := inspection hδ
  obtain ⟨E,F,J,hJ,hT⟩ := tools (by linarith) (MM.square hδ)
  obtain ⟨D,hD⟩ := available
  let c := 1+a+r
  obtain ⟨L,hL,hl⟩ := polylog (show 0 < c by unfold c; omega) hδ
  obtain ⟨R,hR₀,hR⟩ := bits_poly P Q H J' C G G' E F c
  let W := workC U A B V J + Z
  have hW : 0 < W := by unfold W workC answerC; positivity
  let X := bound c D L W
  have hX : 0 < X := by unfold X bound; positivity
  refine ⟨c,20+X,R,by unfold c;omega,by positivity,fun n p m => ?_⟩
  by_cases h₀ : n = 0 ∨ p = 0
  · refine ⟨1,_,_,Nat.one_pos,logarithm_pos _,empty_works hS h₀ R hR₀,?_⟩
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
    obtain ⟨b,k,hb,hk⟩ := hpost n p m (by omega) (by omega)
    have how := (work_ok full hp hq' hu' hh hf' hT').append hb
    obtain ⟨p',hp'⟩ := synthesis hD how (hR n p m (by omega) (by omega))
    have hwk : ((workW full n p m t w w' v i j + k : ℕ):ℝ) ≤
        W*((extent n p m:ℝ)^(9/4+δ)+(width m:ℝ)^(exponent full δ)) := by
      rw [Nat.cast_add,show W = workC U A B V J + Z by rfl,add_mul]
      exact add_le_add (work_budget full hδ hU hA hB hV hJ ht hw hw' hv hj) hk
    refine ⟨_,p',_,logarithm_pos _,le_rfl,hp',?_⟩
    exact (install_budget full hδ hL hW hl (by omega) hwk D).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))

theorem combined_compact {ε : ℝ} {S : ResultLaw} {full : Bool}
    (hε : 0 < ε) (he : S.Empty) (ha : After full S (ε/2)) : Compact S (price full) ε := by
  have h := prime_transfers (fun _ h => Prime.speed_all h)
  have hw : ∀ δ : ℝ, 0 < δ → Stage.Warm δ := fun _ hδ => Meso.warm hδ (h.small _ hδ)
  have ht := hw _ (by norm_num : (0:ℝ) < 1/2)
  have hδ := half_pos hε
  have hM := Meso.middle hδ (h.small _ hδ) (h.medium _ (half_pos hδ))
  have hL := pivotLocal hδ (fun _ h' => Local.Improve.speed h' h.stationary ht)
  have hS := Stage.main (first_stage ht hδ.le) hL hM
  have hfinal := from_stage hδ hS (hw _ hδ) he ha
  rwa [show ε/2+ε/2 = ε by ring] at hfinal

theorem combined_speed {ε : ℝ} {S : ResultLaw} {full : Bool}
    (hε : 0 < ε) (he : S.Empty) (ha : After full S (ε/2)) : S.Speed (price full) ε :=
  (combined_compact hε he ha).speed

theorem law_empty (full : Bool) : (law full).Empty := by
  intro n p m K _ he a
  exact empty_realizes full he a

theorem compact (full : Bool) {ε : ℝ} (hε : 0 < ε) : Compact (law full) (price full) ε :=
  combined_compact hε (law_empty full) (plain full _)

theorem speed {ε : ℝ} (hε : 0 < ε) : Speed ε :=
  combined_speed hε (law_empty true) (plain true _)

namespace Quick

/-- The fast version returns a realizing point, its support, and a
named maximal minor. Minimality of that support is not required. -/
def Speed (ε : ℝ) := (law false).Speed (599/200) ε

theorem speed {ε : ℝ} (hε : 0 < ε) : Speed ε :=
  combined_speed hε (law_empty false) (plain false _)

theorem postprocess {R : ResultLaw} {ε : ℝ} (hε : 0 < ε)
    (he : R.Empty) (hp : PostSpeed R (ε/2)) : R.Speed (599/200) ε :=
  combined_speed (full := false) hε he hp

end Quick
end Rank2.Primal

