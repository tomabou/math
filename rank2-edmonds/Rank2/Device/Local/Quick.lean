import Rank2.Device.Local.Panel

/-! A local pivot at an arbitrary scale. The loop over scales and the
choice of the magnitude of the perturbation use the same routine. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace Rank2.Device.Pivot
open Online OnlineLocal Local Local.Improve
variable {X Y : Type}

structure LocalStep where
  f : Guard OnlineLocal.Plan
  c : ℕ
  run : OnlineLocal.Executes f.spec c

@[noinline,nospecialize] def install (w : Assembly) (i : ℕ) (hi : 2 ≤ i) : LocalStep :=
  ⟨Guard.wrap (w.f.spec.plan i w.l), Profile.multiplier w.c, by
    rw [Guard.spec_wrap]
    exact Profile.execute w.run hi⟩

def localStep (u : X → Station) (v : Y → Boundary) (x : Panel X Y) : LocalStep :=
  install (assemble u v x) x.i x.hi

variable {u : X → Station} {v : Y → Boundary}

theorem quick (hu : Serves u) (hv : Borders v) {ε : ℝ} (hε : 0 < ε) (E : ℕ) :
    ∃ x l D P, 0 < D ∧ OnlineLocal.Rated (localStep u v x).f.spec ε E l D P := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨x,c,hc⟩ := mounted hu hv hδ
  obtain ⟨H,hH⟩ := peak_bound c
  obtain ⟨C,hC,hc'⟩ := Scale.scale_uniform E hδ hc.positive
  refine ⟨x,demand ((assemble u v x).l+1) E,4*10^9*C^4+1,H,by positivity,?_⟩
  simp only [localStep,install,Guard.spec_wrap]
  intro d n p m k hk he hd
  have hp := Profile.coverage hk he hd
  obtain ⟨w,ha⟩ := hc.available hp
  obtain ⟨j,hj,hx⟩ := Scale.final_rate hε (hc' m k w hk he ha.price) hd.1 hd.2.1
  rw [Profile.plan,dite_eq_left hp]
  exact ⟨j,ha.wins hH hj,hx⟩

end Rank2.Device.Pivot
