import Rank2.OnlineFrame.Relay
import Rank2.Forest.FrameSeries
import Rank2.Online.Ordinal

/-! Every iteration forms its divisor before inspecting an update.
Even the empty sum writes its neutral scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

variable [Fintype I] [Fintype J] [Address I] [Address J]
  [Numbered I] [DecidableEq I]
  {m : Bank A I J} {k : Tail A B I J}
variable {R : Input A I J} {u : Bank A I Unit} {v : Bank A Unit J}

open Numbered

theorem sum_cost (e : T → Code A Scalar) (l : List T) :
    AtLeast (Code.sumList e l) (l.length+1) := by
  induction l with
  | nil => intro K _ _ h x; exact le_rfl
  | cons j l ih =>
    intro K _ _ h x
    have h' := ih h x
    simp only [Code.sumList,Code.add,Code.run,Run.bind_work,Arith.cost,Run.step,
      List.length_cons]
    omega

omit [DecidableEq I] in
theorem divisor_cost (u : Bank A I Unit) (r : Bank A Unit I) :
    AtLeast (Code.isZero (divisorCode u r)) (size I+1) := by
  intro K _ _ h x
  let f (i : I) := Code.mul (r () i) (u i ())
  have hf := sum_cost f (ordered Finset.univ) h x
  rw [length_ordered,Finset.card_univ,← size_card] at hf
  change _ ≤ 1 + (((Code.sumList f (ordered Finset.univ)).run h x).work + 1) + 1
  exact hf.trans (by omega)

theorem update_cost (k : Tail A B I J) (L : Labels I J) :
    AtLeast (updateCode m R L u v k) (size I+1) := by
  unfold updateCode firstCode
  exact AtLeast.weaken (AtLeast.cond (AtLeast.none _) (AtLeast.none _)
    (divisor_cost _ _)) (by omega)

theorem cycle_cost [DecidableEq J] (L : Labels I J) (u : Bank A I Unit) (v : Bank A Unit J) :
    Paid (Flow.save Code.fst (cycle L u v)) (size I+1) := by
  unfold cycle pulse Flow.retain
  exact ((((Paid.after (update_cost _ _) _).save _).bind _).save _)

end Rank2.OnlineFrame
