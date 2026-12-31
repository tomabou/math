import Rank2.OnlineFrame.Turn
import Rank2.OnlineFrame.Control

/-! Nonempty blocks pay for at least one complete row sweep,
even when no changes to the data were necessary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Numbered UniformForest Forest.Space

theorem paid_aux {L : Type} {V : L → Wire} {n : ℕ} {p : Flow B V}
    (hp : Paid p n) (q : Code A B) : Paid (Flow.after q p) n := by
  intro D W no k
  exact AtLeast.weaken (AtLeast.seq
    (AtLeast.none _) (hp _ _ _ _)) (by omega)

theorem full_row [Fintype I] [Fintype J] (q : Bank A I J) (hn : 0 < Fintype.card I) :
    AtLeast (Code.matrix q) (Fintype.card J) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  intro K _ _ h x
  let f (i : I) := ((Code.tab (q i)).run h x).work
  exact (AtLeast.tab (q i) h x).trans (le_mass f i)


open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {r : Input A s.Past J}

theorem floor_cost (L : Labels s.Past J) (hn : 0 < Fintype.card s.Next) :
    Paid (s.update L r y z) (Fintype.card J) := by
  unfold Turn.update
  rw [ite_eq_right (Nat.ne_of_gt hn)]
  unfold batch prepare Flow.keep
  apply paid_aux
  apply Paid.after
  exact AtLeast.weaken (AtLeast.pair (AtLeast.none _)
    (AtLeast.pair (full_row _ hn) (AtLeast.none _))) (by omega)

end Rank2.OnlineFrame
