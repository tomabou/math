import Rank2.Fast.Labels
import Rank2.Fast.AvoidBound

/-! Quasilinear deterministic equality classes over arbitrary fields. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Label

theorem label_upper {s U V : ℝ} (hs : 1 ≤ s) (hn : 0 < n) (hm : n ≤ m)
    (hu : (u:ℝ) ≤ U*(m:ℝ)^s) (hv : (v:ℝ) ≤ V*((2*m:ℕ):ℝ)^s) (t : ℕ) :
    ((9*n+t*(n*33+(u+v+30*m)):ℕ):ℝ) ≤
      ((72+U+V*2^s)*(m:ℝ)^s)*(t+1:ℝ) := by
  have hh := growing hs (hn.trans_le hm)
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr hm)
  have h₂ := mul_scale hv
  push_cast at h₂ ⊢
  have h₃ : 9*(n:ℝ)+(n*33+((u:ℝ)+v+30*m)) ≤ (72+U+V*2^s)*(m:ℝ)^s := by
    linarith only [hh,h₁,h₂,hu]
  exact le_trans (show _ ≤ (9*(n:ℝ)+(n*33+((u:ℝ)+v+30*m)))*(t+1:ℝ) by
    nlinarith [Nat.cast_nonneg (α := ℝ) v,Nat.cast_nonneg (α := ℝ) m])
    (mul_le_mul_of_nonneg_right h₃ (by positivity))

theorem labels (hε : 0 < ε) : LabelSpeed ε := by
  let s := 1+ε/2
  have hs : 1 < s := by unfold s; linarith
  have h₀ : 0 < ε/2 := by linarith
  obtain ⟨a,D,P,hD,hf⟩ := family h₀
  obtain ⟨l,V,Q,hV,he⟩ := multipoint h₀
  obtain ⟨U,hU,hu⟩ := towers hs hD (show 0 < 2 by decide)
  obtain ⟨R,hR⟩ := probe_bits P Q
  obtain ⟨L,hL,hc⟩ := absorption (show 0 < 72+U+V*2^s by positivity)
    (show s < 1+ε by unfold s; linarith)
  refine ⟨a+l,L*2^(1+ε),R,by positivity,fun d n hd => ?_⟩
  by_cases h : n = 0
  · subst n
    exact ⟨_,_,no_query d R,by push_cast; positivity⟩
  have hn : 0 < n := by omega
  obtain ⟨m,hm,hlm,hhm⟩ := pad n hn
  obtain ⟨p,u,hp,hpu⟩ := hu d P (hf d (by omega)) m hm
  obtain ⟨q,v,hq,hqv⟩ := he d (2*m) (by omega) hm.twice
  have ht := probe_ok hn hm hlm hp hq (hR n m hhm)
  obtain ⟨t,ht'⟩ := hm
  refine ⟨_,_,label_ok ht hn (hlm.trans_eq ht'),?_⟩
  have hw := (label_upper hs.le hn hlm hpu hqv t).trans (hc m t ht'.symm)
  have hi : m ≤ 2*width n := by unfold width; omega
  have hw' := bound_scale (by linarith : 0 ≤ 1+ε) hL.le hi hw
  simpa only [Nat.cast_ofNat] using hw'

end Rank2.Fast

