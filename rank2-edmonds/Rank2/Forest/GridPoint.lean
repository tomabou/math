import Rank2.Forest.GridCanonical

/-! A uniform point theorem. The only possible field extension needed
to interpret the output has degree at most two, even in characteristic
two. In that case *any* root of X²+X+1 suffices if the marker is 1. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Extension Pencil Module Polynomial

variable {K L : Type} [Field K] [Field L] {α : K} {r : L}
    {m n p : ℕ} {full : Bool} {a : Data n p m K} {y : Triple.Reply n p m}

theorem Valid.ascend (h : Valid full a α y) (f : K →+* L) :
    Valid full (extend f a) (f α) y := by
  have he : decode (f α) y = f ∘ decode α y := by
    funext i
    simp [decode,apply_ite f]
  rw [Valid,he]
  exact Primal.Realization.ascend h f

theorem Canonical.odd (h : Canonical full a y α) (he : (1:K)+1 ≠ 0) :
    Third α ∧ Valid full a α y :=
  h.2.resolve_right (fun v => he v.2.1)

theorem Canonical.either [DecidableEq K] (h : Canonical full a y α) (f : K →+* L) (hr : Root r) :
    if α = 1 then Third r ∧ Valid full (extend f a) r y
      else Third (f α) ∧ Valid full (extend f a) (f α) y := by
  rcases h.2 with ⟨ht,hv⟩|⟨he,_,hv⟩
  · rw [ite_eq_right ht.2];exact ⟨ht.map f,hv.ascend f⟩
  · rw [ite_eq_left he];exact ⟨hr.third,hv L f r hr⟩

theorem Root.degree (K : Type) [Field K] [Algebra K L] (hr : Root r) :
    ∃ E : IntermediateField K L, Module.Finite K E ∧ finrank K E ≤ 2 ∧ r ∈ E := by
  let Z : Primal.Pack 1 2 K := ((1 : Sq (Fin 2) K),fun _ => companion K)
  have hd : Primal.Decodes (algebraMap K L) Z (fun _ => r) := by
    refine ⟨![1,r],fun h => one_ne_zero (congrFun h 0),?_,fun i => ?_⟩
    · change ((algebraMap K L).mapMatrix (1 : Sq (Fin 2) K)) *ᵥ ![1,r] = _
      rw [map_one,Matrix.one_mulVec]
    · have hv : r*r = r+1 := by rw [← sq];exact hr
      change ((companion K).map (algebraMap K L)) *ᵥ ![1,r] = r • ![1,r]
      funext j
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      fin_cases j <;> simp [companion,hv]
      exact add_comm _ _
  obtain ⟨E,he,hh,hE⟩ := hd.finite
  exact ⟨E,he,hh,hE 0⟩

theorem Canonical.two (h : Canonical full a y α) (L : Type) [Field L] [Algebra K L]
    [IsAlgClosed L] :
    ∃ E : IntermediateField K L, Module.Finite K E ∧ finrank K E ≤ 2 ∧
      ∃ z : E, Third z ∧ Valid full (extend (algebraMap K E) a) z y ∧
        ((α ≠ 1 ∧ z = algebraMap K E α) ∨ (α = 1 ∧ (1:K)+1 = 0 ∧ Root z)) := by
  obtain ⟨r,hr⟩ := root_exists L
  obtain ⟨E,hE,hd,hi⟩ := hr.degree K
  refine ⟨E,hE,hd,?_⟩
  rcases h.2 with ⟨ht,hv⟩|⟨he,hc,hv⟩
  · exact ⟨_,ht.map _,hv.ascend _,Or.inl ⟨ht.2,rfl⟩⟩
  · let z : E := ⟨r,hi⟩
    have hz : Root z := by
      apply Subtype.ext
      exact hr
    exact ⟨z,hz.third,hv _ _ _ hz,Or.inr ⟨he,hc,hz⟩⟩

theorem subcubic (C : ℝ) (hC : 0 < C) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧
      ∀ n p m : ℕ, (extent n p m : ℝ) ≤ C * width m →
      ∃ (q : Auto n p m) (w : ℕ), AutoWorks false q w P ∧
        (w : ℝ) ≤ D*(width m : ℝ)^((299999:ℝ)/100000) ∧ (299999:ℝ)/100000 < 3 := by
  let α : ℝ := 9/4+499/100000
  let β : ℝ := 299999/100000
  obtain ⟨A,P,hA,h⟩ := automatic false (show (0:ℝ) < 499/100000 by norm_num)
  refine ⟨A*(C^α+1),P,by positivity,fun n p m hN => ?_⟩
  obtain ⟨q,w,hq,hw⟩ := h n p m
  rw [show Assembly.exponent false (499/100000) = β by unfold β; norm_num [Assembly.exponent]] at hw
  refine ⟨q,w,hq,hw.trans ?_,by norm_num⟩
  have hn := Real.rpow_le_rpow (by positivity) hN (show 0 ≤ α by unfold α; norm_num)
  rw [Real.mul_rpow hC.le (by positivity)] at hn
  have hm := Real.rpow_le_rpow_of_exponent_le (Assembly.width_one m)
    (show α ≤ β by unfold α β; norm_num)
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left hm (by positivity))) le_rfl) hA.le

end Rank2.Triple
