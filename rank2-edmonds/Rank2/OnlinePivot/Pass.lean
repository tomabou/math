import Rank2.OnlinePivot.Crew
import Rank2.OnlinePivot.Bank
import Rank2.OnlinePivot.Radius
import Rank2.PivotLocal.Pass
import Rank2.OnlineLocal.Contract

/-! Rates and executable procedures for a single scale of the schedule.
The choice of a witness below occurs only in a source-cost index.
All dimensions invoke the same fixed routine for local improvement. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Rank2.OnlinePivot
open Online PivotLocal

structure Given (Q l : ℕ) (R : UniformMM.Config) where
  C : ℕ
  G : ℕ
  δ : ℝ
  D : ℝ
  P : Polynomial ℕ
  δ_pos : 0 < δ
  D_pos : 0 < D
  bank : Bank Q C G δ R
  plan : OnlineLocal.Plan
  valid : OnlineLocal.Rated plan δ ((Q+4)^400) l D P

structure ScaleAt (i j : ℕ) : Prop where
  low : 200 ≤ j
  high : j ≤ 225
  fits : i*4+1 ≤ j
  bound : i*7 ≤ 400

variable {Q l z d n p m r i j B : ℕ} {R : UniformMM.Config}

namespace Given

theorem available (g : Given Q l R) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (hi : i*7 ≤ 400) :
    ∃ t, Local.Improve.Wins (g.plan d n p m (r^i)) (r^i) t g.P ∧
      (t:ℝ) ≤ g.D*(width m:ℝ)^g.δ*((width m:ℝ)^2+width m*((r^i:ℕ):ℝ)^9) := by
  subst r
  have hu := Scale.unit Q m
  refine g.valid _ _ _ _ _ (pow_pos hu _) ?_ h
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hu hi).trans (Scale.bound Q m)

theorem panel_bound (u : ScaleAt i j) (hr : r = Scale.radius Q m) :
    4*width m ≤ r^j*r^j := by
  subst r
  rw [← pow_add]
  exact (Scale.length Q m).trans (Nat.pow_le_pow_right (Scale.unit Q m) (by have := u.low;omega))

noncomputable def team (g : Given Q l R) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (u : ScaleAt i j) :
    Team d n p m (r^j) (r^(j+1)) (thinCost g.C (r^j) g.δ) (g.C*(r^j*r^j))
      (g.G*(4*r^(j+1))) (r^(j+2)) (r^i) (g.available h hr u.bound).choose g.P := by
  have hq : Q ≤ r := hr.symm ▸ Scale.big Q m
  have hs := panel_bound u hr
  have hu : 1 ≤ r := hr.symm ▸ Scale.unit Q m
  have hj := g.bank.large.trans hq
  refine ⟨g.bank.rig hq u.low u.high,by rw [Fintype.card_fin];exact h.1.trans hs,
    by rw [Fintype.card_fin];exact h.2.1.trans hs,?_,?_,g.plan d n p m (r^i),
    (g.available h hr u.bound).choose_spec.1⟩
  · simp only [Line,Fintype.card_prod,Fintype.card_fin]
    unfold width at hs
    omega
  · rw [← pow_mul,mul_comm 64,mul_assoc]
    apply le_trans _ (Nat.pow_le_pow_right hu u.fits)
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)

noncomputable def pass (g : Given Q l R) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (u : ScaleAt i j) (B a : ℕ) : Walk d n p m :=
  (g.team h hr u).play (B*r^a+1)

theorem pass_ok (g : Given Q l R) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (u : ScaleAt i j) (B a b t : ℕ)
    (hm : b+i*2 = 400) (ha : a+t ≤ 1198)
    (hl : 800 ≤ t) (hc : 400+i*9 ≤ t) (hf : j*4 ≤ t) :
    ∃ w, Rapid d n p m (B*r^a) (100*r^b) (B*r^a+1) w
      (tax g.G g.C g.P i j d m r) (g.pass h hr u B a) ∧
      (w:ℝ) ≤ Rates.factor B g.C g.D * Rates.base r 1198 g.δ := by
  have hu : 1 ≤ r := hr.symm ▸ Scale.unit Q m
  have hu' : 1 ≤ (r:ℝ) := by exact_mod_cast hu
  have hlen : 4*width m ≤ r^400 := hr.symm ▸ Scale.length Q m
  have hwidth : width m ≤ r^400 := by omega
  have hout : 100*m ≤ 100*r^b*(r^i)^2 := by
    rw [mul_assoc,← pow_mul,← pow_add,hm]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left ..) hwidth)
  have ht := (g.available h hr u.bound).choose_spec.2
  exact ⟨_,(g.team h hr u).rapid (pow_pos hu _) hout,
    Rates.phase hu' g.δ_pos g.D_pos ha
      (Rates.core_cost hu' g.δ_pos g.D_pos hwidth hl hc ht)
      (Rates.thin_cost hu' g.δ_pos u.high hf g.C) B⟩

def stepPrice (Q z d n p m : ℕ) :=
  z*((Q+4)^400+3)*limit (d+n+p+m)+4096

@[noinline, nospecialize] def passEC (s : Guard (Given Q l R))
    (e : OnlineLocal.Executes s.spec.plan z) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (u : ScaleAt i j) (B a : ℕ) :
    EC (s.spec.pass h hr u B a) (stepPrice Q z d n p m+18) 1 := by
  have hq : Q ≤ r := hr.symm ▸ Scale.big Q m
  have hc : z*limit (d+n+p+m+r^i+1) ≤ stepPrice Q z d n p m := by
    unfold stepPrice
    rw [Nat.mul_assoc z]
    exact (Nat.mul_le_mul_left z (step_width hr u.bound)).trans (Nat.le_add_right ..)
  exact teamEC (s.spec.team h hr u) (s.spec.bank.rigEC hq u.low u.high)
    ((e d n p m (r^i)).mono hc le_rfl) (Nat.le_add_left ..) (B*r^a+1)

end Given
end Rank2.OnlinePivot
