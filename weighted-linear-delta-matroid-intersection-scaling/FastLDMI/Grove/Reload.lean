import FastLDMI.Grove.Contact

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def readNext (v : Axis V) (x : Store V K) (d a : Decision V K) (i j : V) := do
  let b ← common v x.m i j
  test b (fun _ => opened v x i j)
    (fun _ => transfer v a (exterior v x.B d) i j)

theorem readNext_val (v : Axis V) (C : Finset V) (m : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) (i j : V) :
    (readNext v (hold (layer C m x d u) x.B) d (undo (layer C m x d u)) i j).val =
      (next C m x d u).B i j := by
  simp only [readNext,bind_val,test_val,common_val,opened_val,hold,
    transfer_val v _ (exterior_val v x.B d)]
  change _ = reload (layer C m x d u) i j
  simp only [reload,of_apply]
  split
  · simp only [below]
    cases packet ((layer C m x d u).nodes ((layer C m x d u).m i)) <;> rfl
  rfl

theorem readNext_le (v : Axis V) (x : Store V K) (d a : Decision V K) (i j : V) :
    (readNext v x d a i j).time ≤ 560 := by
  simp only [readNext,bind_time,common_time,test_time]
  split
  · have := opened_le v x i j
    omega
  have := transfer_le v a (exterior_le v x.B d) i j
  omega

def fill (v : Axis V) (C : Finset V) (h : V) (x : Store V K) (m : V → V)
    (d a b : Decision V K) :=
  Rack.materialize v C m h (transfer v b (readNext v x d a))

theorem fill_val (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q p f C d)
    (g : Beam C x.q p f) (v : Axis V) (h : V) :
    (fill v C h (hold (layer C P.mate x d 1) x.B) (next C P.mate x d 1).m d
      (undo (layer C P.mate x d 1)) (Prune.shear univ (next C P.mate x d 1))).val =
      (clean C P.mate x d 1).B := by
  apply Rack.materialize_val v h (Rack.across (Unit.done z w g).scene)
  exact transfer_val v _ (readNext_val v C P.mate x d 1)

theorem fill_le (v : Axis V) (C : Finset V) (h : V) (x : Store V K) (m : V → V)
    (d a b : Decision V K) :
    (fill v C h x m d a b).time ≤ 5072*(v.len+1+Hunt.Code.pairs m C) :=
  Rack.materialize_le v C m h (transfer_le v b (readNext_le v x d a))


end
end FastLDMI.Grove.Code
