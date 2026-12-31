import Rank2.OnlineMerge.Many
import Rank2.OnlineLocal.Guard

/-! The input for simultaneous avoidance is a radix and three finite
integer tensors. The field-independent procedure is assembled here. -/
set_option autoImplicit false
namespace Rank2.Device.Batch
open Online

structure Table where
  matrix : UniformMM.Config
  radix : ℕ
  ok : 2 ≤ radix

namespace Table

def target (t : Table) : Guard OnlineMerge.Align :=
  Guard.wrap (OnlineMerge.align t.matrix t.radix)

theorem target_eq (t : Table) :
    t.target.spec = OnlineMerge.align t.matrix t.radix :=
  Guard.spec_wrap _

@[noinline,nospecialize] def execute (t : Table) :
    OnlineMerge.ManyEC t.target.spec := by
  rw [target_eq]
  exact OnlineMerge.alignEC t.matrix t.ok

theorem admits {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Table, OnlineMerge.Many t.target.spec ε := by
  obtain ⟨k,hk⟩ := OnlineFast.radix_for (by linarith : 0 < ε/2)
  obtain ⟨B,C,_,hB⟩ := UniformMM.square hk.pos
  refine ⟨⟨B,k,hk.min⟩,?_⟩
  rw [target_eq]
  exact OnlineMerge.many hk hB

end Table
end Rank2.Device.Batch
