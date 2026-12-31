import Rank2.OnlineLocal.Factory
import Rank2.LocalSpeed.Rate

/-! An online local step. The running procedure has a logarithmic
simulation multiplier and zero additive work. The bound on the work
of the scalar source program is the same as in the size-wise proof. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Improve
variable {ε : ℝ}

theorem quick (hε : 0 < ε)
    (st : ∀ η : ℝ, 0 < η → StationRun.Fast η)
    (hw : ∃ f c a, Online.Warm f (1/2) ∧ Nonempty (Online.Executes f c a)) :
    Quick ε := by
  intro E
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨v,c,i,l,B,hi,hc,⟨e⟩⟩ := factory hδ st hw
  obtain ⟨H,hH⟩ := peak_bound c
  obtain ⟨C,hC,hc'⟩ := Scale.scale_uniform E hδ hc.positive
  refine ⟨v.plan i l,demand (l+1) E,4*10^9*C^4+1,H,Profile.multiplier B,
    by positivity,?_,⟨Profile.execute e hi⟩⟩
  intro d n p m k hk he hd
  have hp := Profile.coverage hk he hd
  obtain ⟨w,ha⟩ := hc.available hp
  obtain ⟨j,hj,hx⟩ := Scale.final_rate hε (hc' m k w hk he ha.price) hd.1 hd.2.1
  rw [Profile.plan,dite_eq_left hp]
  exact ⟨j,ha.wins hH hj,hx⟩

end Rank2.OnlineLocal
