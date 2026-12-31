import Rank2.OnlineFast.Labels

/-! Quasilinear scalar equality classes with an alphabet requirement
depending on the radix alone. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Fast Fast.Label Polynomial
variable {k : ℕ} {ε : ℝ}

def Classes (k : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d n : ℕ, 2*k ≤ d → ∃ w, LabelsOK (groups k d n) w P ∧ (w:ℝ) ≤ D*(width n:ℝ)^(1+ε)

theorem labels (h : Radix k ε) : ∃ D P, 0 < D ∧ Classes k ε D P := by
  have hε := h.pos
  let s := 1+ε/2
  have hs : 1 < s := by unfold s; linarith
  have h₀ : 0 < ε/2 := by linarith
  obtain ⟨D,P,hD,hf⟩ := family h.min h₀ (h.loose (by linarith))
  obtain ⟨V,Q,hV,he⟩ := multipoint h.min h₀ (h.loose (by linarith))
  obtain ⟨U,hU,hu⟩ := growth hs hD (show 0 < 2 by decide)
  obtain ⟨R,hR⟩ := probe_bits P Q
  obtain ⟨L,hL,hc⟩ := absorption (show 0 < 72+U+V*2^s by positivity)
    (show s < 1+ε by unfold s; linarith)
  refine ⟨L*2^(1+ε),R,by positivity,fun d n hd => ?_⟩
  by_cases hn : n = 0
  · subst n
    rw [groups]
    exact ⟨_,no_query d R,by push_cast; positivity⟩
  have hn' : 0 < n := by omega
  have hm := dyad n
  obtain ⟨hlm,hhm⟩ := rounded hn'
  obtain ⟨u,hp,hpu⟩ := hu hf hd _ hm
  obtain ⟨v,hq,hqv⟩ := he d _ hd hm.twice
  have ht := probe_ok hn' hm hlm hp hq (hR n _ hhm)
  have hh := ceiling_is n
  have hw := (label_upper hs.le hn' hlm hpu hqv (depth 2 n)).trans (hc _ _ hh.symm)
  have hi : ceiling n ≤ 2*width n := by unfold width; omega
  have hw' := bound_scale (by linarith : 0 ≤ 1+ε) hL.le hi hw
  have hg : groups k d n = tag k d hn' hm hlm (depth 2 n) := by
    cases n with
    | zero => contradiction
    | succ n => rfl
  rw [hg]
  exact ⟨_,label_ok ht hn' (hlm.trans_eq hh),by simpa only [Nat.cast_ofNat] using hw'⟩

end Rank2.OnlineFast
