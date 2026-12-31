import Rank2.OnlineMerge.Rope

/-! An explicit family for the ordered product, with a common polynomial
height bound and a common work constant. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast Polynomial
variable {j k : ℕ} {D ε : ℝ}

theorem ropes (r : ℕ) (he : 1 < 1+ε) (hD : 0 < D) (hk : 0 < k) :
    ∃ U : ℝ, 0 < U ∧ ∀ {d P}, OnlineFast.Family j ε D P → 2*j ≤ d →
      ∀ n, ∀ hn : Dyad n, ∃ w, BuildsRope (rope j d r k n hn) w P ∧
        (w:ℝ) ≤ U*(n:ℝ)^(1+ε) := by
  obtain ⟨U,hu,hbase,hstep⟩ := dilation he (by norm_num : (0:ℝ) < 2)
    (show 0 < Merge.factor r k D (1+ε) by unfold Merge.factor; positivity)
  refine ⟨U,hu,fun {d P} hf hd n hn => ?_⟩
  refine dyadic (X := fun n => ∀ hn : Dyad n, ∃ w, BuildsRope (rope j d r k n hn) w P ∧
    (w:ℝ) ≤ U*(n:ℝ)^(1+ε)) ?_ ?_ hn hn
  · intro _
    rw [rope,OnlineFast.bisect_one]
    exact ⟨_,singleton_ok d r k P,by simpa using hbase⟩
  · intro m hm ih _
    obtain ⟨w,hp,hw⟩ := ih hm
    obtain ⟨u,hq,hu⟩ := hf d (k*m) hd (Nat.mul_pos hk hm.pos)
    rw [rope,OnlineFast.bisect_two _ _ hm]
    refine ⟨_,join_ok hm hp hq,le_trans ?_ (hstep m)⟩
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hw,cross_bound (r:=r) he hm.pos hu]

end Rank2.OnlineMerge
