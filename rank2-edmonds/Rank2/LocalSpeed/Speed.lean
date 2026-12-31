import Rank2.LocalSpeed.Rate
/-! A single improvement uses a warm solver and a growing forest on
restrictions. It never calls a rank solver of the requested final
complexity on the original problem. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}


theorem speed (hε : 0 < ε)
    (st : ∀ η : ℝ, 0 < η → Forest.Station.Speed η)
    (hw : Stage.Warm (1/2)) : Speed ε := by
  intro E
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨c,l,hc⟩ := factory hδ st hw
  obtain ⟨H,hH⟩ := peak_bound c
  obtain ⟨C,hC,hc'⟩ := Scale.scale_uniform E hδ hc.positive
  refine ⟨demand l E,4*10^9*C^4+1,H,by positivity,?_⟩
  intro d n p m k hk he hd
  obtain ⟨a,w,ha⟩ := supply hc hk he hd.2.2
  obtain ⟨j,hj,hx⟩ := Scale.final_rate hε (hc' m k w hk he ha.price) hd.1 hd.2.1
  exact ⟨program a n p,j,ha.wins hH hj,hx⟩

end Rank2.Local.Improve

