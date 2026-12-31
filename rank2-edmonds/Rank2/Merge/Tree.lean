import Rank2.Merge.Bounds

/-! Cost and correctness of the simultaneous merge on a dyadic upper
bound. Neither the number of variables nor the number of tests needs
to be a power of two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
variable {D V e U : ℝ} {M : ℕ} {Q : ℕ[X]}

def budget (P Q : ℕ[X]) (M t u b h : ℕ) :=
  h + P.eval (b+h+M) + Q.eval (b+h+t+u)

def Level (d t c u r M n : ℕ) (P Q : ℕ[X]) (U e ε : ℝ) :=
  ∀ s, s ≤ n → (1+c)*n ≤ M →
    ∃ (p : Proc d t s c u r) (w : ℕ), Solves p w (budget P Q M t u) ∧
      (w:ℝ) ≤ ((width t:ℝ)*M)^(1+ε)*(U*(n:ℝ)^e)

theorem unitLevel (_he : 1 < e) (hε : 0 < ε) (hV : 0 < V) (hv : V ≤ U)
    (hm : width u ≤ M)
    (hf : ∃ (p : Proc d t 1 c u r) (w : ℕ), Endpoint p w Q ∧
      (w:ℝ) ≤ V*(space t u:ℝ)^(1+ε)) :
    Level d t c u r M 1 P Q U e ε := by
  intro s hs _
  have hu := hV.trans_le hv
  interval_cases s
  · obtain ⟨p,hp⟩ := empty d t c u r (budget P Q M t u)
    exact ⟨p,0,hp,by simp only [Nat.cast_zero]; positivity⟩
  obtain ⟨p,w,hp,hw⟩ := hf
  refine ⟨p,w,?_,hw.trans ?_⟩
  · intro K _ _ g b h z a hz ha
    obtain ⟨y,hy,hyz,hr⟩ := hp K g b h z a hz (fun i => (ha i).good)
    exact ⟨y,hy.weaken le_rfl (Nat.le_add_left ..),hyz,hr⟩
  · rw [Nat.cast_one,Real.one_rpow,mul_one,mul_comm _ U,space,Nat.cast_mul]
    gcongr

theorem stepLevel (he : 1 < e) (hε : 0 < ε) (hD : 0 < D)
    (hf : Family c r D e P) (hm : Fintype.card (Slot u r) ≤ M)
    (hstep : ∀ n : ℕ, 2*(U*(n:ℝ)^e)+splitC c D e*(n:ℝ)^e ≤ U*((2*n:ℕ):ℝ)^e)
    (hn : Fast.Dyad n) (ih : Level d t c u r M n P Q U e ε) :
    Level d t c u r M (2*n) P Q U e ε := by
  intro s hs hnm
  let N := (1+c)*(2*n)
  have hn' := hn.pos
  have h₀ : 0 < N := by unfold N; positivity
  have hu : (1+c)*n ≤ M := le_trans (Nat.mul_le_mul_left _ (by omega)) hnm
  obtain ⟨l,k,rfl,hl,hk⟩ : ∃ l k, s = l+k ∧ l ≤ n ∧ k ≤ n :=
    ⟨min n s,s - min n s,by omega,by omega,by omega⟩
  obtain ⟨p,w,hp,hw⟩ := ih l hl hu
  obtain ⟨p',v,hp',hv⟩ := ih k hk hu
  obtain ⟨q,i,hi,hq⟩ := hf _ _ _ _ h₀ hnm (card_block hs) hm
  have ht : l+k ≤ N := hs.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hc := fork_ok h₀ hnm ht (card_block (by omega : l ≤ 2*n))
    (card_block (by omega : k ≤ 2*n)) hm hp hp' hq (fun b h => Nat.le_add_right ..)
  refine ⟨_,_,hc,?_⟩
  have hwork := fork_work he hε hD hn' (h₀.trans_le hnm) hi t
  have hx := mul_le_mul_of_nonneg_left (hstep n)
    (show 0 ≤ ((width t:ℝ)*M)^(1+ε) by positivity)
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [hw,hv,hwork,hx]

theorem tree (hε : 0 < ε) (he : 1 < e) (hD : 0 < D) (hV : 0 < V)
    (hf : Family c r D e P) :
    ∃ U : ℝ, 0 < U ∧ ∀ d t u M Q,
      width u ≤ M → Fintype.card (Slot u r) ≤ M →
      (∃ (p : Proc d t 1 c u r) (w : ℕ), Endpoint p w Q ∧
        (w:ℝ) ≤ V*(space t u:ℝ)^(1+ε)) →
      ∀ n, Fast.Dyad n → Level d t c u r M n P Q U e ε := by
  obtain ⟨U,hU,hbase,hstep⟩ := Fast.dilation he hV
    (show 0 < splitC c D e by unfold splitC; positivity)
  refine ⟨U,hU,fun d t u M Q hm hj hu n hn => ?_⟩
  exact Fast.dyadic (X:=fun n => Level d t c u r M n P Q U e ε)
    (unitLevel he hε hV hbase hm hu) (fun _ => stepLevel he hε hD hf hj hstep) hn

end Rank2.Merge
