import Rank2.Eliminate.All
import Rank2.Synth.Select
import Rank2.TreeList.Leaves

/-! Both universal obligations are decided by finite variable
elimination. The second is only required in characteristic zero. -/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

def judge (f : Bool → Fml) : Bool :=
  Eliminate.valid false (f false) && Eliminate.valid true (f true)

theorem judge_iff (f : Bool → Fml) :
    judge f = true ↔ ∀ z, Universal z (f z) := by
  rw [judge,Bool.and_eq_true,Eliminate.valid_iff,Eliminate.valid_iff]
  exact ⟨fun h z => by cases z; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

end Rank2.Synth.Strategy
