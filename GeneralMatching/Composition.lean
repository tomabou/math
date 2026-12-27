import GeneralMatching.Growth

/-! §6　任意の二つの正規化入力に対する時間の合成。 -/
namespace GM
open scoped BigOperators
noncomputable section

def coefficient (C z : ℝ) := 2 * factor C * (4*(2:ℝ)^z) + 12500

theorem combine_two {G H J : Graph} {C z : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z)
    (a : H.n ≤ 2*G.n ∧ H.m ≤ 4*G.m) (b : J.n ≤ 2*G.n ∧ J.m ≤ 4*G.m) :
    factor C * rate z H + factor C * rate z J + 10900*G.m + 1600 ≤
      coefficient C z * rate z G := by
  have hf : 0 ≤ factor C := by unfold factor; positivity
  have hm := rate_edges hz G
  have ha := mul_le_mul_of_nonneg_left (rate_expand hz a.1 a.2) hf
  have hb := mul_le_mul_of_nonneg_left (rate_expand hz b.1 b.2) hf
  unfold coefficient
  linarith only [ha,hb,hm,rate_one z G]

theorem two_means {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {f : A × B → ℕ} {g : A → ℕ} {h : B → ℕ} {m : ℕ} {c d : ℝ}
    (hs : ∀ i, f i ≤ g i.1 + h i.2 + 10900*m + 1600)
    (hg : (𝔼 a, (g a:ℝ)) ≤ c) (hh : (𝔼 b, (h b:ℝ)) ≤ d) :
    (𝔼 i, (f i:ℝ)) ≤ c+d+10900*m+1600 := by
  refine le_trans (b:=𝔼 i : A × B, ((g i.1:ℝ)+h i.2+10900*m+1600))
    (Finset.expect_le_expect (fun i _ => ?_)) ?_
  · exact_mod_cast hs i
  · rw [mean_prod]
    simp only [Finset.expect_add_distrib,Fintype.expect_const]
    exact add_le_add (add_le_add (add_le_add hg hh) le_rfl) le_rfl

end
end GM
