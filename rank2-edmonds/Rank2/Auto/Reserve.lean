import Rank2.Online.Base

/-! A loop can pay for enumeration without increasing its multiplier.
Each executed addition reserves a share for one enumeration step. -/
set_option autoImplicit false
namespace Rank2.Online
variable {N c a b j n v t w u : ℕ}

def Saved (N c j w v : ℕ) : Prop :=
  ∃ d : ℕ, d+j ≤ c*w ∧ v ≤ d*rate (N+w)

theorem Saved.init (hc : j+1 ≤ c) (hv : v ≤ 16384) : Saved N c j 1 v := by
  refine ⟨1,by omega,?_⟩
  rw [Nat.one_mul]
  exact hv.trans (rate_large _)

theorem Saved.prepend (h : Credit N c a t u) (g : Saved N c b w v)
    (hc : a+j+1 ≤ c) :
    Saved N c (b+j) (t+(w+1)) (u+(v+48)) := by
  obtain ⟨d,hd,hv⟩ := g
  refine ⟨c*t+a+(d+1),?_,?_⟩
  · rw [Nat.mul_add c t,Nat.mul_succ c]
    omega
  · rw [Nat.add_mul (c*t+a),Nat.succ_mul]
    exact Nat.add_le_add
      (h.trans (Nat.mul_le_mul_left _ (rate_mono (by omega))))
      (Nat.add_le_add (hv.trans (Nat.mul_le_mul_left _ (rate_mono (by omega))))
        (le_trans (by decide : 48 ≤ 16384) (rate_large _)))

theorem Saved.settle (h : Saved N c ((j+1)*(n+1)) w v)
    (ht : t ≤ listCost j n) (hn : n ≤ w) :
    Credit N c 0 w (t+v+16) := by
  obtain ⟨d,hd,hv⟩ := h
  have hg := ht.trans (listCost_rate (show n ≤ N+w by omega))
  have he := show 16 ≤ 1*rate (N+w) by rw [Nat.one_mul];exact le_trans (by decide : 16 ≤ 16384) (rate_large _)
  apply (Nat.add_le_add (Nat.add_le_add hg hv) he).trans
  rw [← Nat.add_mul,← Nat.add_mul]
  rw [Nat.add_mul j,Nat.one_mul] at hd
  exact Nat.mul_le_mul_right _ (by omega)

end Rank2.Online

