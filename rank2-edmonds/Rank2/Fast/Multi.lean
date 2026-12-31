import Rank2.Fast.Evaluate

/-! The multipoint evaluation bound includes building all product trees,
all Newton steps, and passing individual array entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

theorem eval_upper (n u w t v : ℕ) :
    evalTime n u w t v ≤ (45*n+u+3*w+v)*(t+1) := by
  unfold evalTime invTime
  ring_nf
  omega

theorem absorption {D s e : ℝ} (_hD : 0 < D) (h : s < e) :
    ∃ L : ℝ, 0 < L ∧ ∀ (n t : ℕ), 2^t = n →
      (D*(n:ℝ)^s)*(t+1:ℝ) ≤ L*(n:ℝ)^e := by
  obtain ⟨L,hL,hq⟩ := MM.absorb ⌈D⌉₊ (by positivity : 0 ≤ (2:ℝ)^s)
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h)
  refine ⟨L,hL,fun n t hn => ?_⟩
  have he (v : ℝ) : (n:ℝ)^v = ((2:ℝ)^v)^t := by
    rw [← hn,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num),
      mul_comm,Real.rpow_mul_natCast (by norm_num)]
  rw [he s,he e,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.le_ceil D)
    (by positivity)) (by positivity)).trans (hq t)

def Multi (ε : ℝ) :=
  ∃ (a : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d n : ℕ, a ≤ d → Dyad n → ∃ (q : Down d n) (w : ℕ),
      Evaluates q w P ∧ (w:ℝ) ≤ D*(n:ℝ)^(1+ε)

theorem multipoint (hε : 0 < ε) : Multi ε := by
  let s := 1+ε/2
  have hs : 1 < s := by unfold s; linarith
  obtain ⟨a,D,P,hD,hf⟩ := family (show 0 < ε/2 by linarith)
  obtain ⟨U,hU,hp⟩ := towers hs hD (by decide : 0 < 2)
  obtain ⟨V,hV,hv⟩ := scales hs hD hU
  obtain ⟨Q,hQ⟩ := eval_poly_bound P
  obtain ⟨L,hL,hl⟩ := absorption (show 0 < 45+U+3*D+V by positivity)
    (show s < 1+ε by unfold s; linarith)
  refine ⟨a,L,Q,hL,fun d n hd hn => ?_⟩
  have hf' := hf d hd
  have hp' := hp d P hf'
  obtain ⟨q,w,hq,hw⟩ := hf' n hn.pos
  obtain ⟨r,u,hr,hu⟩ := hp' n hn
  obtain ⟨l,v,hl',hv'⟩ := hv d P hf' hp' n hn
  obtain ⟨t,ht⟩ := hn
  obtain ⟨i,hi⟩ := newton hq ht.symm.le
  refine ⟨_,_,evaluate_ok hr hi hq hl' ht.symm (hQ n),?_⟩
  have hw' : (w:ℝ) ≤ D*(n:ℝ)^s := hw
  refine (Nat.cast_le.mpr (eval_upper n u w t v)).trans ?_
  push_cast
  refine le_trans ?_ (hl n t ht.symm)
  exact mul_le_mul_of_nonneg_right (by
    linarith only [growing hs.le (show 0 < n by rw [ht]; positivity),hu,hw',hv']) (by positivity)

end Rank2.Fast

