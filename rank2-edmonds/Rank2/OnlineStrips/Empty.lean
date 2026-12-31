import Rank2.OnlineFrame.Absent

/-! The canonical empty packet is independent of the predecessor.
The logical equality uses empty row types. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable {U : Type} [Fintype U] [Fintype J]

def tiny (A : Wire) (U J : Type) [Fintype U] [Fintype J] :
    Flow A (fun _ : Labels U J => Program.Live U J) :=
  .send Sum.inr (.pair (.matrix fun _ _ => .lit false) (.pair
    (.matrix fun _ _ => .lit false) (.matrix fun _ _ => .lit false)))

@[macro_inline] def tinyEC [Address U] (h : Fintype.card U = 0) (hc : 2 ≤ c) :
    FF (tiny A U J) c 9 :=
  FF'.send (view:=id) Sum.inr (EC.pair (vacantEC h hc)
    (EC.pair (vacantEC h hc) (vacantEC h hc)))

variable [Fintype I] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]

theorem tiny_update (s : Turn I J T)
    (L : Labels s.Past J) (r : Program.Input A s.Past J)
    (a : Bank A I J) (z : Bank A (I ⊕ T) J) (he : Fintype.card s.Next = 0) :
    s.update L r a z = tiny A s.Next J := by
  unfold Turn.update tiny
  rw [ite_eq_left he]
  have h₁ : Padding.names s.exchange L = Sum.inr :=
    funext (fun i => (impossible he i).elim)
  have empty {V : Type} (x : Bank A s.Next V) : x = (fun _ _ => .lit false) :=
    funext (fun i => (impossible he i).elim)

  rw [h₁,Padding.prepare,empty (Padding.arrange _ _),empty (Padding.left _ _),
    empty (Padding.arrange _ _)]
end Rank2.OnlineStrips
