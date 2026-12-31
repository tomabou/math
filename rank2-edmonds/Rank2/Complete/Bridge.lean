import Rank2.Complete.Kernel
import Rank2.OnlineStart.Verified
import Rank2.OnlineLoop.Verified

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Complete
open UniformResult OnlineExtension Polynomial

variable {ε : ℝ}

theorem connected (h : OnlineLoop.Given) : OnlinePhase.Certified :=
  OnlinePhase.certified (OnlineLoop.provided OnlineStart.enter h)

theorem compressed (h : OnlineLoop.Given) (hε : 0 < ε) :
    ∃ (f : Program) (A : ℝ), Guarantees f ε A :=
  obtain_program (connected h) hε

theorem standard (h : OnlineLoop.Given) (hε : 0 < ε) :
    ∃ (f : Program) (A : ℝ), 0 < A ∧ f.Checked ε ∧
      ∀ full, Stable (f.run full) ∧ Statement (f.run full) full
        (fun n p m => A * ((extent n p m:ℝ)^(9/4+ε) +
          (width m:ℝ)^((if full then (7:ℝ)/2 else 599/200)+ε))) := by
  obtain ⟨f,D,hD,hg,hf⟩ := compressed h hε
  refine ⟨f,D*2,by positivity,hg,fun full => ⟨(hf full).1,(hf full).2.mono ?_⟩⟩
  intro n p m
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (times hε full n p m) hD.le

end Rank2.Complete

