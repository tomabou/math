import FastLDMI.Execution.Subcall.Code

/-! # Six concrete movement and query routines -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

structure Moves {W : Type} (m : Motion T I K W) where
  sizes : Translation m.sizes
  trial : ∀ z, Translation (m.trial z)
  individual : Translation m.individual
  low : ∀ z, Translation (m.low z)
  high : Translation m.high
  advance : Translation m.advance

variable [Field K] [DecidableEq K] {data : Label m i}

def convoy (g : MM.Kernels) (h : Geometry m i N u data) :
    Moves ((Gliding.Convoy.program g K m i N u data h).complete (unitMotion g h)) := by
  let w := Tier.Emit.ordinal m
  let k := Tier.Emit.ordinal i
  let t := Tier.Emit.ordinal (Numeric.Entry.Code.width m i)
  let v := Global.both m i
  let seed := Global.terminal h.vertex_pos i
  constructor
  · exact Translation.graph (fun a => do
      let B ← Pulse.fst a
      let j ← Pulse.snd a
      let D ← Pulse.fst j
      let l ← Pulse.snd j
      Gliding.Stations.assess w v t data.M B D l)
  · exact fun _ => Translation.graph (fun a => Pulse.invoke (Gliding.Ruler.quoteAll w k t v g.menu a))
  · exact Translation.graph (fun a => Pulse.invoke (Gliding.Ship.quote w v g.menu a))
  · exact fun _ => Translation.graph (fun a => Pulse.invoke (Gliding.Ruler.raiseAll w t v seed g.menu a))
  · exact Translation.expr (Sprint.execute t w v seed g.menu)
  · exact Translation.graph (fun a => Pulse.invoke (Gliding.Convoy.perform w v seed g.menu a))

end
end FastLDMI.Subcalls
