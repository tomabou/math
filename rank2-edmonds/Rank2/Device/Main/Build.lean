import Rank2.Device.Main.Price
import Rank2.Device.Main.Pair
import Rank2.Device.Assets.Supply
import Rank2.Complete.Proof

/-! The compiler is now closed. Its source has no executable procedure
arguments, including those that depend on the dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Rank2.Device
open Complete UniformResult
variable {ε : ℝ}

structure Source where
  outer : UniformMM.Config
  passes : Pair Assets.compile

@[noinline,nospecialize] def build (s : Source) : Program :=
  ⟨s.outer,kernel Assets.compile s.passes⟩

def Valid (s : Source) (ε : ℝ) : Prop :=
  0 < (build s).kernel.l ∧
    (∃ C D, Resize.Valid s.outer C D (panel C D (9/4+ε)) (9/4+ε)) ∧
    (build s).kernel.Checks (ε/4)

theorem source (hε : 0 < ε) : ∃ s : Source, Valid s ε := by
  obtain ⟨B,C,D,hv⟩ := setup hε
  obtain ⟨p,hl,hp⟩ := pair Assets.supplies (by positivity : 0 < ε/4)
  exact ⟨⟨B,p⟩,hl,⟨C,D,hv⟩,hp⟩

theorem Valid.works {s : Source} (h : Valid s ε) (hε : 0 < ε) :
    ∃ A, Guarantees (build s) ε A := by
  obtain ⟨A,P,hA,hw⟩ := verified (build s).kernel hε h.1 h.2.2
  obtain ⟨C,D,hv⟩ := h.2.1
  refine ⟨_,add_pos hA hv.factor_pos,⟨⟨C,D,_,hv⟩,h.2.2⟩,fun full => ?_⟩
  have hs := stable hw (build s).arithmetic full
  exact ⟨hs,statement hs (verify hv hw hA rfl full)⟩

end Rank2.Device
