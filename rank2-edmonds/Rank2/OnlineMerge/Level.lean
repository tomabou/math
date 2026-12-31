import Rank2.OnlineMerge.Local

/-! The recurrence counts two recursive calls, the complete
re-centering of every chart and all the requested restrictions. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast Polynomial
variable {d t s n l k c u r M w : ℕ} {B : UniformMM.Config}
    {P Q : ℕ[X]} {D U V e ε : ℝ}

theorem stepLevel (he : 1 < e) (hε : 0 < ε) (hD : 0 < D) (hU : 0 < U)
    (hf : Service B c r D e P) (hm : Fintype.card (Slot u r) ≤ M)
    (hstep : ∀ n : ℕ, 2*(U*(n:ℝ)^e)+splitC c D e*(n:ℝ)^e ≤ U*((2*n:ℕ):ℝ)^e)
    (hn : Dyad n) {p : Part d t n c u r} (ih : Level p M P Q U e ε) :
    Level (branch B M p) M P Q U e ε := by
  intro s hs hnm
  unfold branch
  split
  next h =>
    subst s
    exact ⟨0,blank_ok _ _ _ _ _ _,by simp only [Nat.cast_zero];positivity⟩
  let N := (1+c)*(2*n)
  have hn' := hn.pos
  have h₀ : 0 < N := by unfold N; positivity
  have hu : (1+c)*n ≤ M := le_trans (Nat.mul_le_mul_left _ (by omega)) hnm
  let j := min n s
  let i := s-j
  have hl : j ≤ n := min_le_left ..
  have hk : i ≤ n := by unfold i j;omega
  have hji : j+i=s := by unfold i j;omega
  obtain ⟨a,hp,hw⟩ := ih j hl hu
  obtain ⟨v,hp',hv⟩ := ih i hk hu
  obtain ⟨b,hi,hq⟩ := hf _ _ _ _ h₀ hnm (card_block (hji.trans_le hs)) hm
  have ht : j+i ≤ N := (hji.trans_le hs).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hc := fork_ok h₀ hnm ht (card_block (by omega : j ≤ 2*n))
    (card_block (by omega : i ≤ 2*n)) hm hp hp' hq (fun b h => Nat.le_add_right ..)
  refine ⟨_,recast_ok hji hc,?_⟩
  have hwork := fork_work he hε hD hn' (h₀.trans_le hnm) hi t
  have hx := mul_le_mul_of_nonneg_left (hstep n)
    (show 0 ≤ ((width t:ℝ)*M)^(1+ε) by positivity)
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [hw,hv,hwork,hx]

theorem all_levels (hε : 0 < ε) (he : 1 < e) (hD : 0 < D) (hV : 0 < V)
    (hf : Service B c r D e P) (hz : Endpoints k c r ε V Q) :
    ∃ U : ℝ, 0 < U ∧ ∀ d t u M, (2*k+capacity c)*space t u ≤ d →
      width u ≤ M → Fintype.card (Slot u r) ≤ M →
      ∀ n hn, Level (tree B k d t c u r M n hn) M P Q U e ε := by
  obtain ⟨U,hU,hbase,hstep⟩ := dilation he hV
    (show 0 < splitC c D e by unfold splitC; positivity)
  refine ⟨U,hU,fun d t u M hd hm hj n hn => ?_⟩
  refine dyadic (X:=fun n => ∀ hn, Level (tree B k d t c u r M n hn) M P Q U e ε)
    ?_ ?_ hn hn
  · intro _
    rw [tree,OnlineFast.bisect_one]
    exact unitLevel hV hbase hm (hz d t u hd) hε
  · intro i hi ih _
    rw [tree,OnlineFast.bisect_two _ _ hi]
    exact stepLevel he hε hD hU hf hj hstep hi (ih hi)

end Rank2.OnlineMerge
