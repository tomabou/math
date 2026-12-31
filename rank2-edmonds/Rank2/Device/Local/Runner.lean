import Rank2.Device.Interface
import Rank2.OnlineLocal.Factory

/-! A square station is specified by a radix, a multiplication table
and the parameters of a compiled station. -/
set_option autoImplicit false
namespace Rank2.Device.Pivot
open Online OnlineLocal
variable {X : Type}

structure Reader (X : Type) where
  op : X
  B : UniformMM.Config
  k : ℕ
  hk : 2 ≤ k

structure Readout where
  f : Guard RunnerPlan.Family
  l : ℕ
  c : ℕ
  run : RunnerPlan.Works f.spec l c

@[noinline,nospecialize] def link (r : Station) (B : UniformMM.Config) (k : ℕ) (hk : 2 ≤ k) :
    Readout :=
  ⟨Guard.wrap (RunnerPlan.family B k r.f.spec),2*k+r.l,r.c+4096,
    by rw [Guard.spec_wrap];exact RunnerPlan.start B hk r.run⟩

def read (mk : X → Station) (s : Reader X) : Readout := link (mk s.op) s.B s.k s.hk

theorem reading {mk : X → Station} (h : Serves mk) {ε : ℝ} (hε : 0 < ε) :
    ∃ x D P, 0 < D ∧ RunnerPlan.Valid (read mk x).f.spec ε (read mk x).l D P := by
  obtain ⟨x,D,P,hD,hf⟩ := h ε hε
  obtain ⟨k,hk⟩ := OnlineFast.radix_for hε
  obtain ⟨B,U,Q,hU,hB⟩ := StationRun.supports hk hD P
  refine ⟨⟨x,B,k,hk.min⟩,U,Q,hU,?_⟩
  simp only [read,link,Guard.spec_wrap]
  intro d m p hd hm hp
  have ht : 2*k ≤ d := (Nat.le_add_right (2*k) (mk x).l).trans
    ((Nat.le_mul_of_pos_right _ (by unfold Rank2.width;positivity)).trans hd)
  refine hB d m p ht (by unfold Rank2.width;omega) _ (hf d m p ?_ hm hp)
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd

end Rank2.Device.Pivot
