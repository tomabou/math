import Rank2.Online.Storage

/-! Comparing concrete allocation, access and control costs with the
arithmetic program's accounting. A rate unit covers either one block of
fixed overhead or one dictionary operation in the largest table. -/
set_option autoImplicit false
namespace Rank2.Online

def rate (N : ℕ) : ℕ := 8192 * limit N

variable {N M c d a b w w' u x y z : ℕ}

theorem rate_mono (h : N ≤ M) : rate N ≤ rate M :=
  Nat.mul_le_mul_left _ (limit_mono h)

theorem rate_large (N : ℕ) : 16384 ≤ rate N := by
  unfold rate limit
  omega

theorem rate_read {I A : Type} (t : Store I A) (i : I) (h : t.tree.depth ≤ limit N) :
    (t.read i).work ≤ rate N := by
  have := (t.read_cost i).1
  unfold rate limit at *
  omega

theorem rate_put {I A : Type} (t : Store I A) (i : I) (v : A)
    (h : t.tree.depth ≤ limit N) : (t.put i v).work ≤ rate N := by
  have := (t.put_cost i v).1
  unfold rate limit at *
  omega

def Credit (N c b w v : ℕ) := v ≤ (c*w+b)*rate (N+w)

namespace Credit

theorem sm (N c : ℕ) (hx : x ≤ 16384) : Credit N c 1 0 x := by
  unfold Credit
  rw [Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.add_zero]
  exact hx.trans (rate_large N)

theorem extend (h : Credit N c a w x) (he : c*w+a ≤ d*w'+b) (hn : N+w ≤ M+w')
    (hx : y ≤ x := by first | exact le_rfl | omega) : Credit M d b w' y :=
  hx.trans (h.trans (Nat.mul_le_mul he (rate_mono hn)))

theorem mono (h : Credit N c a w x) (he : c ≤ d) (hb : a ≤ b) : Credit N d b w x :=
  h.extend (Nat.add_le_add (Nat.mul_le_mul_right _ he) hb) le_rfl

theorem plus (h : Credit N c a w x) (g : Credit M c b w' y)
    (hm : M ≤ N+w := by omega) : Credit N c (a+b) (w+w') (x+y) := by
  unfold Credit at *
  have hw := rate_mono (show N+w ≤ N+(w+w') by omega)
  have hv := rate_mono (show M+w' ≤ N+(w+w') by omega)
  have e : c*(w+w')+(a+b) = (c*w+a)+(c*w'+b) := by rw [Nat.mul_add]; omega
  rw [e,Nat.add_mul]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ hw))
    (g.trans (Nat.mul_le_mul_left _ hv))

theorem tick (h : Credit N c a w x) (hz : z ≤ rate (N+w)) :
    Credit N c (a+1) w (x+z) := by
  unfold Credit at *
  rw [← Nat.add_assoc,Nat.succ_mul]
  exact Nat.add_le_add h hz

theorem charge (h : Credit N c a w x) (hz : z ≤ 16384 := by decide) :
    Credit N c (a+1) w (x+z) :=
  h.tick (hz.trans (rate_large _))

theorem spend (h : Credit N c a w x) (hu : a ≤ c*u) :
    Credit N c 0 (w+u) x :=
  h.extend (by rw [Nat.mul_add]; omega) (by omega)

theorem cost (h : Credit N c a w x) (hu : 0 < u) (ha : a ≤ c) :
    Credit N c 0 (w+u) x :=
  h.spend (ha.trans (Nat.le_mul_of_pos_right _ hu))

theorem join (h : Credit N c a w x) (g : Credit M c b w' y)
    (hm : M ≤ N+w := by omega) (hz : z ≤ 16384 := by decide) :
    Credit N c (a+b+1) (w+w') (x+y+z) :=
  (h.plus g hm).charge hz

end Credit
end Rank2.Online
