import FastLDMI.Grove.Update

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def restore (v : Axis V) (C : Finset V) (h : V) (t : Store V K)
    (f : V → K) (d : Decision V K) := do
  let a ← Pulse.eval (Arbor.Code.unwind v K) t
  let y ← separate v t
  let w ← clear v y
  produce v C h t y f d a w.1 w.2

theorem restore_val (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q p f C d)
    (g : Beam C x.q p f) (v : Axis V) (h : V) :
    (restore v C h (hold (layer C P.mate x d 1) x.B) f d).val = outcome C P.mate x d 1 f := by
  simp only [restore,bind_val,separate_val,clear_val]
  exact produce_val z w g v h

theorem restore_le (v : Axis V) (C : Finset V) (h : V) (t : Store V K)
    (f : V → K) (d : Decision V K) :
    (restore v C h t f d).time ≤ 8800*(v.len+1+Hunt.Code.pairs (scatter t) C) := by
  have r : ∀ a, (do
      let y ← separate v t
      let w ← clear v y
      produce v C h t y f d a w.1 w.2).time ≤
      8250*(v.len+1+Hunt.Code.pairs (scatter t) C) := by
    intro a
    rw [bind_time]
    have k := separate_le v t
    have b := block (clear_le v (separate v t).val) (q:=fun w =>
      produce v C h t (separate v t).val f d a w.1 w.2) (fun _ => produce_le ..)
    change _ ≤ 1870*(v.len+1)+1+5300*(v.len+1+Hunt.Code.pairs (scatter t) C) at b
    omega
  exact (block (eval_le ..) r).trans (by omega)

def proceed (v : Axis V) (C : Finset V) (h : V) (m : V → V)
    (x : Store V K) (f : V → K) (d : Decision V K) := do
  let t ← skeleton v C m x d 1
  restore v C h t f d

theorem proceed_val (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q p f C d)
    (g : Beam C x.q p f) (v : Axis V) (h : V) :
    (proceed v C h P.mate x f d).val = outcome C P.mate x d 1 f := by
  rw [proceed,bind_val,skeleton_val]
  exact restore_val z w g v h

open Hunt.Code
theorem proceed_le (z : Scene P C x L) (v : Axis V) (h : V) (m : V → V)
    (f : V → K) (d : Decision V K) :
    (proceed v C h m x f d).time ≤
    11500*(v.len+1+pairs x.m C+pairs (clean C m x d 1).m C) := by
  rw [proceed,bind_time,skeleton_val]
  have r := restore_le v C h (hold (layer C m x d 1) x.B) f d
  change _ ≤ 8800*(v.len+1+pairs (clean C m x d 1).m C) at r
  have := skeleton_le z v h m d 1
  omega


end
end FastLDMI.Grove.Code
