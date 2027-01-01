import FastLDMI.Audit.Mass.Lower

/-! # The lower callbacks with one potential repricing step -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral Global Global.Covered
  Global.Action Pulse Numeric.Machine
noncomputable section

set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3900

variable {t m : ℕ} {K I : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices}
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ} {z : Zone}
    {x : Global.Frame t m I K} {y : Global.State t m I K}
    {q : Request (Fin t) (Fin m)} {P : Finset (Fin m)} {d : Fin m → ℕ} {c j B : ℕ}
    {l : Dual.Limits}

variable (w : Installed p v k)
include w

theorem after_consume (g : (engine p).Normal x A b) (a : (cache p v).active z x)
    (low : z.high = false) (run : (engine p).call x (.consume z.marked) y c)
    (frame : Dual.Frame l (engine p) x) (size : History.Small l B) :
    gauge y ≤ 2*gauge x.raw + 10 * (Fintype.card I : ℤ) * (B + 4 : ℤ) := by
  obtain ⟨s,h⟩ := engine_good g.toGood
  have now : Global.Active p v z x.raw := a
  have e := Mass.consume (w.covered.low x.tree x.raw.raw.grid) (w.prices x.tree x.raw.raw.grid)
    s.actual h (now.low low).active s.ground.located (F:=(B:ℤ)+4) (by positivity)
    (observation g.toGood frame size)
  rw [←s.mounted.1] at e
  let q := Lower.consume p.cfg p.pricer x.raw.raw.digits z.marked x.raw.raw.mem
  have op : command p x.tree x.raw.raw (.consume z.marked) (output x.raw.raw q.val)
      (q.time+1+15) := chain_of (Action.eval q) (committed _)
  rw [compare_run w.covered run op]
  exact e

theorem after_prepare {L : ℕ} (g : (engine p).Normal x A b) (a : (cache p v).active z x)
    (low : z.high = false) (cap : z.cap = some L) (pos : 0 < L)
    (run : (engine p).call x (.prepare L) y c)
    (frame : Dual.Frame l (engine p) x) (size : History.Small l B) :
    gauge y ≤ 2*gauge x.raw + 10 * (Fintype.card I : ℤ) * (B + 4 : ℤ) := by
  obtain ⟨s,h⟩ := engine_good g.toGood
  have now : Global.Active p v z x.raw := a
  have d := w.covered.low x.tree x.raw.raw.grid
  have on := (now.low low).active
  obtain ⟨m₀,j,op,_⟩ := Lower.prepare_spec d s.actual h on s.ground.located cap pos
  have e := Mass.prepare d (w.prices x.tree x.raw.raw.grid) s.actual h on
    s.ground.located cap pos (observation g.toGood frame size) op
  rw [←s.mounted.1] at op
  have act : command p x.tree x.raw.raw (.prepare L) (output x.raw.raw m₀)
      (4+1+j+1+1+15) := by
    apply chain_of (Action.run (op:=Tail.prepare p.cfg p.pricer x.raw.raw.digits
      p.base p.power) (Pulse.join x.raw.raw.mem L) op)
    exact committed _
  rw [compare_run w.covered run act]
  exact e


end
end FastLDMI.Audit.Mass
