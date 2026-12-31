import Rank2.Forest.GridAuto
import Rank2.Forest.GridSpeed

/-! A field-independent automatic trit certificate. A returned third
scalar of 1 is a marker reserved for characteristic two: either
primitive cube root can then be used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Extension Pencil Code Run Polynomial

variable {m n p w t : ℕ} {full : Bool} {P : Program n p m} {J : ℕ[X]}

theorem auto_works {u : Kernels (Fin 2)} (hu : Extension.Ready u t)
    (hP : Works full P w J) :
    ∃ q : Auto n p m, AutoWorks full q (quadW n p m t w + 11) (autoH J) := by
  obtain ⟨q,hq⟩ := quad hu hP
  have hw₀ : w ≤ quadW n p m t w := by
    have h : w ≤ (18*t+6)*w := Nat.le_mul_of_pos_left _ (by omega)
    unfold quadW;omega
  refine ⟨combine P q,fun K _ _ a => ?_,fun a => ?_⟩
  · have ht := charTwo_ok none a
    by_cases h : (1:K)+1 = 0
    · obtain ⟨hv,hw⟩ := hq K h a
      rw [decide_eq_true h] at ht
      have he : Meets (q.run (height none) a) (exec q a).val (quadW n p m t w)
          (exec q a).peak := ⟨rfl,hw,le_rfl⟩
      have hr := cond_meets (p := q) (q := odd P) ht he
      change Canonical full a (((combine P q).run (height none) a).val.1)
        (((combine P q).run (height none) a).val.2) ∧ _
      unfold combine
      rw [hr.1]
      exact ⟨hv,hr.2.1.trans (by omega)⟩
    · have ha := third_neg h
      obtain ⟨hv,hw⟩ := hP.1 K a (-1) ha
      rw [decide_eq_false h] at ht
      have he := cond_meets (p := q) (q := odd P) ht (odd_ok none a P)
      change (P.run (height none) (a,-1)).work ≤ w at hw
      change Canonical full a (((combine P q).run (height none) a).val.1)
        (((combine P q).run (height none) a).val.2) ∧ _
      unfold combine
      rw [he.1]
      exact ⟨⟨hv.1,Or.inl ⟨ha,hv⟩⟩,he.2.1.trans (by omega)⟩
  · obtain ⟨he,hv,hw,hh⟩ := rational_ok hP q a
    exact ⟨he,hv,hw.trans (by omega),hh⟩

theorem inject_le (n p m : ℕ) :
    injectW n p m + 25 ≤ 1000*(extent n p m * extent n p m) := by
  unfold injectW Primal.dataW Primal.rectW cellW Code.matCost extent
  ring_nf
  omega

theorem of_speed {ε : ℝ} (hε : 0 < ε) (hs : Speed full ε) : AutoSpeed full ε := by
  obtain ⟨A,J,hA,hq⟩ := hs
  obtain ⟨_,hk⟩ := available
  obtain ⟨u,t,hu,_⟩ := hk 2 (by decide)
  refine ⟨1000+(18*t+6)*A,autoH J,by positivity,fun n p m => ?_⟩
  obtain ⟨P,w,hP,hw⟩ := hq n p m
  obtain ⟨q,h⟩ := auto_works hu hP
  refine ⟨q,_,h,?_⟩
  have he := (Nat.cast_le (α := ℝ)).mpr (inject_le n p m)
  have hn : 0 < extent n p m := by unfold extent;omega
  have h₀ := Elim.square_le hn (show 2 ≤ 9/4 + ε by linarith)
  have hv := mul_le_mul_of_nonneg_left hw (show 0 ≤ 18*(t:ℝ)+6 by positivity)
  have hx : 0 ≤ (width m:ℝ)^(Assembly.exponent full ε) := by positivity
  unfold quadW
  push_cast at he ⊢
  linarith only [hv,he,h₀,hx]

theorem automatic (full : Bool) {ε : ℝ} (hε : 0 < ε) : AutoSpeed full ε :=
  of_speed hε (speed full hε)

end Rank2.Triple
