import Rank2.OnlinePivot.Play
import Rank2.OnlinePivot.Enter
import Rank2.PivotLocal.Supplies
import Rank2.UniformMM.Verified

/-! A single multiplication configuration for all thin panels.
Square products and elimination use the fixed ordinal families.
No program here is chosen separately at its input dimension. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxHeartbeats 700000
namespace Rank2.OnlinePivot
open Large Online Online.Batch PivotLocal

structure Bank (Q C G : ℕ) (δ : ℝ) (R : UniformMM.Config) : Prop where
  large : 2000 ≤ Q
  thin : ∀ s : ℕ, 0 < s →
    ∀ (I J E : Type) [Fintype I] [Fintype J] [Fintype E]
      [Address I] [Address J] [Address E],
      Fintype.card I ≤ s*s → Fintype.card J ≤ s*s → Fintype.card E ≤ s →
      MM.Valid (Ordinal.product R (s*s) I J E) (thinCost C s δ) (C*(s*s))
  square : ∀ r ≥ Q, Ordinal.Square r
  solve : ∀ r ≥ Q, Ordinal.Eliminate r G

variable {δ : ℝ} {Q C G s n H w w' t r j : ℕ} {R : UniformMM.Config}

theorem bank (hδ : 0 < δ) : ∃ Q C G R, Bank Q C G δ R := by
  obtain ⟨R,C,_,hC⟩ := UniformMM.thin hδ
  obtain ⟨q,hq⟩ := Ordinal.square_family
  obtain ⟨p,G,hp⟩ := Ordinal.elimination_family
  refine ⟨2000+q+p,3*C+99,G,R,by omega,?_,fun r hr => hq r (by omega),
    fun r hr => hp r (by omega)⟩
  intro s hs I J E _ _ _ _ _ _ hi hj he
  obtain ⟨w,hm,hw⟩ := Ordinal.product_speed hC (Nat.mul_pos hs hs)
    (by linarith) hi hj (he.trans (thin_half _))
    (he.trans (Nat.le_mul_of_pos_right _ hs))
  have hh := Nat.cast_le (α := ℝ) |>.mp (hw.trans (Nat.le_ceil _))
  push_cast at hh
  refine hm.weaken ?_ (Nat.mul_le_mul_right _ (by omega))
  unfold thinCost
  push_cast
  exact hh.trans (Nat.le_add_left ..)

namespace Bank

@[macro_inline] def direct {z k : ℕ}
    (hm : Ordinal.Square r) (he : Ordinal.Eliminate r G)
    (hr : 13 ≤ r) (hk : k ≤ 4096) (hz : 9*k ≤ 4*z) :
    SchemeEC (Scheme.ofOrdinal hm he hr hk hz) :=
  ⟨r^k,fun {_ _ _} _ _ _ _ _ _ => rfl,fun {_ _} _ _ _ _ => rfl,
   fun {_ _ _} _ _ _ _ _ _ => product_price Ordinal.block (r^k),
   fun {_ _} _ _ _ _ => inverse_price Ordinal.block (r^k)⟩

noncomputable def retime (p : Scheme n w H t) (hw : w=w') : Scheme n w' H t :=
  hw ▸ p

@[macro_inline] def retimeEC {p : Scheme n w H t} (e : SchemeEC p) (hw : w=w') :
    SchemeEC (retime p hw) := by subst w'; exact e

noncomputable def make (a : Bank Q C G δ R) (hp : 0 < s)
    (p : Scheme n (s^3) H t) (hn : s+s ≤ n) (hu : n ≤ s*s) :
    Rig s n (thinCost C s δ) (C*(s*s)) t H := by
  have hs : s ≤ n := le_trans (Nat.le_add_right ..) hn
  have hw : s^3 ≤ thinCost C s δ := by
    have h : s^3 ≤ s^4 := Nat.pow_le_pow_right hp (by decide)
    exact h.trans ((show s^4 ≤ 13*((s*s)*(s*s)) by
      rw [show s^4 = (s*s)*(s*s) by ring]
      exact Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_right ..))
  exact ⟨hp,hn,⟨hs.trans hu,Nat.mul_pos hp hp,Nat.le_add_right ..,
    fun {I J E} _ _ _ _ _ _ => Ordinal.product R (s*s) I J E,
    @p.solve,fun {I J E} _ _ _ _ _ _ => a.thin s hp I J E,
    fun {_ _} _ _ _ _ hi hj =>
      Increase.gauss (p.elim (hi.trans hs) (hj.trans hs)) hw (Nat.mul_le_mul_left _ hu)⟩,p⟩

@[macro_inline] def makeEC (a : Bank Q C G δ R) (hp : 0 < s)
    {p : Scheme n (s^3) H t} (e : SchemeEC p) (hn : s+s ≤ n) (hu : n ≤ s*s) :
    RigEC (a.make hp p hn hu) :=
  ⟨⟨R,s*s,e.size,fun {_ _ _} _ _ _ _ _ _ => rfl,@e.solve_eq⟩,e⟩

theorem panel_time (r : ℕ) (hj : 200 ≤ j) : r^(j*3-2+2) = (r^j)^3 := by
  rw [show j*3-2+2=j*3 by omega,pow_mul]

theorem sizes (hr : 2000 ≤ r) (hj : 200 ≤ j) :
    r^j+r^j ≤ r^(j+1) ∧ r^(j+1) ≤ r^j*r^j := by
  constructor
  · rw [pow_succ,← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

noncomputable def rig (a : Bank Q C G δ R) (hr : Q ≤ r) (hj : 200 ≤ j) (hj' : j ≤ 225) :
    Rig (r^j) (r^(j+1)) (thinCost C (r^j) δ) (C*(r^j*r^j))
      (G*(4*r^(j+1))) (r^(j+2)) := by
  have hu := a.large.trans hr
  exact a.make (pow_pos (by omega) _)
    (retime (Scheme.ofOrdinal (a.square _ hr) (a.solve _ hr) (by omega)
      (k:=j+1) (z:=j*3-2) (by omega) (by omega)) (panel_time _ hj))
    (sizes hu hj).1 (sizes hu hj).2

@[macro_inline] def rigEC (a : Bank Q C G δ R) (hr : Q ≤ r) (hj : 200 ≤ j) (hj' : j ≤ 225) :
    RigEC (a.rig hr hj hj') := by
  have hu := a.large.trans hr
  exact a.makeEC (pow_pos (by omega) _)
    (retimeEC (direct (a.square _ hr) (a.solve _ hr) (by omega)
      (k:=j+1) (z:=j*3-2) (by omega) (by omega)) (panel_time _ hj))
    (sizes hu hj).1 (sizes hu hj).2

noncomputable def start (a : Bank Q C G δ R) (hr : Q ≤ r) :
    Scheme (r^401) (r^905) (r^402) (G*(4*r^401)) :=
  Scheme.ofOrdinal (a.square _ hr) (a.solve _ hr) ((by decide : 13 ≤ 2000).trans (a.large.trans hr))
    (k:=401) (z:=903) (by decide) (by decide)

@[macro_inline] def startEC (a : Bank Q C G δ R) (hr : Q ≤ r) : SchemeEC (a.start hr) :=
  direct (a.square _ hr) (a.solve _ hr) ((by decide : 13 ≤ 2000).trans (a.large.trans hr))
    (k:=401) (z:=903) (by decide) (by decide)

end Bank
end Rank2.OnlinePivot
