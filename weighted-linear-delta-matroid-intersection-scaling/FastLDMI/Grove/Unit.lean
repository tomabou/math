import FastLDMI.Grove.Proceed

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code
def run (v : Axis V) (C : Finset V) (h : V) (m : V → V) (x : Store V K)
    (p : ℤ) (f : V → K) := do
  let d ← Hunt.execute v C x.m (Pulse.cell x.B) x.q p f h
  proceed v C h m x f d

structure Done (P : Input V K) (C : Finset V) (x : Store V K)
    (L : Matrix V V K) (p : ℤ) (f : V → K) (r : Result V K) : Prop where
  found : Hunt.Action x.m x.B x.q p f C r.climb
  eqn : r = outcome C P.mate x r.climb 1 f
  pass : Pass P C x L p f 1 r.store (basis C P.mate x r.climb 1 L) r.signal

theorem update (z : Scene P C x L) (g : Beam C x.q p f) (v : Axis V) (h : V) :
    let t := run v C h P.mate x p f
    Done P C x L p f t.val ∧ t.time ≤ 82000*(v.len+1+pairs x.m C+pairs t.val.store.m C) := by
  have b := Hunt.concrete v h (z.ready g)
  simp only [run,bind_val,bind_time,proceed_val z b.1 g v h]
  refine ⟨⟨b.1,rfl,Unit.done z b.1 g⟩,?_⟩
  let d := (Hunt.execute v C x.m (Pulse.cell x.B) x.q p f h).val
  have := b.2
  have := proceed_le z v h P.mate f d
  change _ ≤ 82000*(v.len+1+pairs x.m C+pairs (clean C P.mate x d 1).m C)
  unfold d at *
  omega


end
end FastLDMI.Grove.Code
