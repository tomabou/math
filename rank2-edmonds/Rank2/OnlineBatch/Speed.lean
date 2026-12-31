import Rank2.OnlineBatch.LaunchScale
import Rank2.OnlineBatch.Suppliers
import Rank2.OnlineBatch.Realize
import Rank2.OnlineMerge.Many
import Rank2.Reach.Rows

/-! Online large-gap stage. The arithmetic exponent of the reference
work is 599/200. The only additional size-dependent factors in the
interpreter are logarithmic dictionary allowances. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open OnlineLocal.Border
variable {f : ToolsPlan} {c a : ℕ} {ε : ℝ}

theorem of_procedures {g : OnlineMerge.Align}
    (ht : OnlineLocal.Border.Rated f) (te : OnlineLocal.Border.Executes f c a)
    (hm : OnlineMerge.Many g (1/4)) (me : OnlineMerge.ManyEC g)
    (hε : 0 ≤ ε) :
    ∃ (p : Plan) (C b : ℕ), Online.Batch p ε ∧ Nonempty (BoundedExec p C b) := by
  obtain ⟨Q,l,s,h⟩ := planned Reach.structure_proof ht hm
  exact ⟨s.plan,multiplier Q (c+512),39,s.timed hε,⟨(runWith h te me).run⟩⟩

theorem speed (ht : OnlineLocal.Border.Rated f)
    (te : OnlineLocal.Border.Executes f c a) (hε : 0 ≤ ε) :
    ∃ (p : Plan) (C b : ℕ), Online.Batch p ε ∧ Nonempty (BoundedExec p C b) := by
  obtain ⟨g,hm,⟨me⟩⟩ := OnlineMerge.manySpeed (by norm_num : 0 < (1:ℝ)/4)
  exact of_procedures ht te hm me hε

end Rank2.Online.Batch
