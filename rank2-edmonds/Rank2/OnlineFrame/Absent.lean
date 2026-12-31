import Rank2.OnlineFrame.Turn
import Rank2.OnlineFrame.Filter

/-! Zero-row panels require neither a donor nor an update directory
at runtime. Their three matrices come from empty tabulations. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {r : Input A s.Past J}

theorem impossible {U : Type} [Fintype U] (he : Fintype.card U = 0) (i : U) : False :=
  (Fintype.card_eq_zero_iff.mp he).elim i

@[macro_inline] def vacantEC {U : Type} [Fintype U] [Address U] {p : Bank A U J}
    (he : Fintype.card U = 0) (h : 2 ≤ c) : EC (Code.matrix p) c 2 := by
  let q : Range U := ⟨[], .nil, fun i => (impossible he i).elim⟩
  letI := q.listing
  unfold Code.matrix
  exact EC.tab (a:=0) (fun i => (impossible he i).elim) h

@[macro_inline] def vacantLive {D U : Type} [Fintype U] [Address U] [DecidableEq D]
    {M : Bank A I J} {R : Input A I J} {E : I ⊕ D ≃ U}
    (he : Fintype.card U = 0) (h : 2 ≤ c) : EC (prepare E M R) c 8 :=
  .pair (vacantEC he h) (.pair (vacantEC he h) (vacantEC he h))

def noneHere {I J : Type} [Fintype I] (he : Fintype.card I = 0) : Labels I J :=
  fun i => (impossible he i).elim

@[macro_inline] def absent (L : Labels s.Past J) (he : Fintype.card s.Next = 0)
    (h : 2 ≤ c) : FF (s.update L r y z) c 9 := by
  unfold Turn.update
  rw [ite_eq_left he]
  have ha : names s.exchange L = noneHere he :=
    funext (fun i => (impossible he i).elim)
  rw [ha]
  exact FF'.send (view:=id) (noneHere he) (vacantLive he h)

end Rank2.OnlineFrame
