import Rank2.OnlinePhase.Certified
import Rank2.OnlineOverall.All
import Rank2.OnlineTower.Verified
import Rank2.OnlineExtension.All
import Rank2.UniformResult.Strict

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Complete
open UniformResult OnlineExtension Polynomial

variable {ε : ℝ}

/-- One fixed set of arithmetic procedures, usable with every input
field, input shape and requested output. The two solver procedures in
the kernel already include their costed simulation theorems. -/
structure Program where
  arithmetic : UniformMM.Config
  kernel : OnlineExtension.Kernel

def engine (k : OnlineExtension.Kernel) : OnlineExtension.Engine :=
  install OnlineTower.complete k.run

def Program.run (f : Program) (full : Bool) : Resize.Algorithm :=
  online f.arithmetic (engine f.kernel) full

/-- Both passes are fixed before choosing any dimensions. The supply of
field elements, including extension-field arithmetic, is part of the run. -/
theorem kernel (h : OnlinePhase.Certified) (hε : 0 < ε) :
    ∃ (k : OnlineExtension.Kernel) (D : ℝ) (P : ℕ[X]),
      0 < D ∧ k.Checks (ε/4) ∧ Works (engine k) ε D P := by
  have hv := half_pos hε
  obtain ⟨k,A,Q,hl,hA,hs,hk⟩ := prepare (OnlineOverall.all h) (half_pos hv)
  rw [add_halves] at hk
  obtain ⟨D,P,hD,hw⟩ :=
    OnlineExtension.assemble (T:=OnlineTower.complete) (F:=k.run)
      OnlineTower.complete_ok hk hA hl hv
  rw [add_halves] at hw
  rw [show ε / 2 / 2 = ε / 4 by ring] at hs
  exact ⟨k,D,P,hD,hs,hw⟩

/-- The front end is verified through basic operations for multiplication,
elimination and compression. Both search bounds concern the two code
families whose online executions are fields of the same kernel. -/
def Program.Checked (f : Program) (ε : ℝ) : Prop :=
  (∃ C D E, Resize.Valid f.arithmetic C D E (9/4+ε)) ∧
    f.kernel.Checks (ε/4)

/-- The monitor of rational heights has no influence on the algorithm,
including the recovery mask and the work counter. -/
def Guarantees (f : Program) (ε A : ℝ) : Prop :=
  0 < A ∧ f.Checked ε ∧ ∀ full, Stable (f.run full) ∧
    Statement (f.run full) full (fun n p m => A * Resize.fastTime ε full n p m)

theorem obtain_program (h : OnlinePhase.Certified) (hε : 0 < ε) :
    ∃ (f : Program) (A : ℝ), Guarantees f ε A := by
  obtain ⟨B,C,D,hv⟩ := setup hε
  obtain ⟨k,A,P,hA,hw,hk⟩ := kernel h hε
  refine ⟨⟨B,k⟩,_,add_pos hA hv.factor_pos,⟨⟨C,D,_,hv⟩,hw⟩,fun full => ?_⟩
  have hs := stable hk B full
  exact ⟨hs,statement hs (verify hv hk hA rfl full)⟩

end Rank2.Complete

