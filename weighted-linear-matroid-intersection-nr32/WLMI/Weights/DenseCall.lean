import WLMI.Weights.TiersStep

/-!
# A uniform algorithm for arbitrary real weights on a paired matrix

The top input has at most u^10 pairs. Each reduction uses a threshold
floor(n/u²). After two reductions the extra logarithmic factors are
absorbed by the bottom level's allowance. No numerical parameter of
the weight vector enters the running time.
-/
noncomputable section
namespace WLMI.Flag.Tiers
open LV
variable {K : Type} [Field K] [DecidableEq K] {n J u V W k d s R : ℕ}
  {F : Sharp} {M : MM.Shapes} {S : MM.Square}

theorem Pool.upgrade (h : Pool F M S n J u V W) : Pool F M S n J u V (step J W) :=
  { h with money := h.money.trans (Nat.le_mul_of_pos_left _ (by positivity)) }

def Pool.climb (h : Pool F M S n J u V W) (hd : d+1 ≤ 6) (hr : n ≤ R*u^2)
    (hs : ∀ s, Pool F M S s J u V W → s ≤ R*Ball.quota J → Solves s J d W) :
    Solves n J (d+1) (step J W) := by
  let k := n/u^2
  have hp : 0 < u^2 := pow_pos h.base.1 _
  refine h.proceed hd (k:=k) (Nat.div_le_self _ _) ?_ ?_
  · have ha : n ≤ (k+1)*u^2 := (Nat.lt_mul_div_succ n hp).le.trans_eq (Nat.mul_comm ..)
    calc
      _ = n*n*u^3 := by ring
      _ ≤ (k+1)*u^2*u^10*u^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha h.small)
      _ = (k+1)*u^15 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.funded
  · intro hk
    have hx : 0 < Ball.quota J := Nat.mul_pos (by decide) h.base.2.2
    have ha : k ≤ R := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hr) hp
    exact hs _ (h.cheaper (lt_min h.positive (Nat.mul_pos hk hx)) (min_le_left ..))
      ((min_le_right ..).trans (Nat.mul_le_mul_right _ ha))

def units (J u : ℕ) := (Ball.quota J)^4*u^15

def Pool.bottom (h : Pool F M S n J u (units J u) W)
    (hr : n ≤ u^6*Ball.quota J*Ball.quota J) :
    Solves n J 1 (step J W) := by
  refine h.proceed (by decide : 0+1 ≤ 6) (k:=0) (Nat.zero_le _) ?_ (by intro e; omega)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 2)).trans_eq (by unfold units; ring)

def Pool.mid (h : Pool F M S n J u (units J u) W)
    (hr : n ≤ u^8*Ball.quota J) :
    Solves n J 2 (step J (step J W)) := by
  apply h.upgrade.climb (by decide : 1+1 ≤ 6) (R:=u^6*Ball.quota J) (hr.trans_eq (by ring))
  intro s hs hr
  have hx : Pool F M S s J u (units J u) W := { hs with money := h.money }
  exact hx.bottom hr

def Pool.top (h : Pool F M S n J u (units J u) W) :
    Solves n J 3 (step J (step J (step J W))) := by
  apply h.upgrade.upgrade.climb (by decide : 2+1 ≤ 6) (R:=u^8) (h.small.trans_eq (by ring))
  intro s hs hr
  have hx : Pool F M S s J u (units J u) W := { hs with money := h.money }
  exact hx.mid hr

def factor (F : Sharp) (M : MM.Shapes) (S : MM.Square) :=
  100000^3*1500^4*scale F M S
def denseTime (C n J u : ℕ) := C*n*u^15*(J+4)^17

theorem top_cost (F : Sharp) (M : MM.Shapes) (S : MM.Square) (n J u : ℕ) :
    n*step J (step J (step J (scale F M S*(J+4)^7*units J u))) ≤
      denseTime (factor F M S) n J u := by
  have hh : units J u ≤ (1500*(J+4))^4*u^15 := by
    unfold units Ball.quota; gcongr; omega
  apply le_trans (Nat.mul_le_mul_left n
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left (scale F M S*(J+4)^7) hh)))))
  change n*step J (step J (step J _)) ≤ _
  unfold step denseTime factor
  generalize J+4 = v
  exact le_of_eq (by ring)

def paired (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (hn : 0 < n) (hu : n ≤ u^10) (hj : n+n+n ≤ 2^J) :
    CallBound n (samples J) (policy J 3) none (denseTime (factor F M S) n J u)
      (risk J 3) (denseTime (factor F M S) n J u) := by
  have hp : 0 < J := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hj; omega)
  have hx : 0 < Ball.quota J := Nat.mul_pos (by decide) hp
  have h : Pool F M S n J u (units J u) (scale F M S*(J+4)^7*units J u) :=
    ⟨hn,hu,hj,Nat.le_mul_of_pos_left _ (pow_pos hx _),le_rfl⟩
  exact CallBound.weaken (h.top) (top_cost ..) le_rfl (top_cost ..)

end WLMI.Flag.Tiers
