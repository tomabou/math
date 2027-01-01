import FastLDMI.Audit.Harvest.Roll
import FastLDMI.Canopy.Color

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {W : Type} [DecidableEq W] {k : ℕ} (z : Axis W) (g : Diagram W k)

def lower (a : Fin k) (y : W) : Replay (Harvest.Code.lower g a y) :=
  link (reference g.d) fun d =>
  link (reference d.decode) fun t =>
  link (read t y) fun o =>
  option o (fun _ => literal false) (fun b =>
    link (reference g.bit) fun f =>
    link (read f a) fun r =>
    read r b)

def red (y : W) : Replay (Harvest.Code.red z g y) :=
  link (reference g.d) fun d =>
  link (reference d.decode) fun t =>
  link (read t y) fun o =>
  option o (fun _ =>
    link (reference d.odd) fun r =>
    eqIndex z y r) (fun b =>
    link (reference g.red) fun f =>
    read f b)

def side (e y : W) : Replay (Harvest.Code.side z g e y) :=
  link (reference g.d) fun d =>
  link (reference d.decode) fun t =>
  link (read t e) fun o =>
  option o (fun _ =>
    link (reference d.odd) fun r =>
    link (eqIndex z e r) fun a =>
    test a (fun _ => red z g y) (fun _ => literal false))
    (fun i => lower g i y)

def sides : Replay (Harvest.Code.sides z g) :=
  tab z fun e => tab z (side z g e)

def shade (a : Finset W) (b : W → W → Bool) (y : W) :
    Replay (Harvest.Code.shade z a b y) :=
  link (countOn z a fun e =>
    link (read b e) fun r =>
    read r y) fun n =>
  odd n

end
end FastLDMI.Audit.HarvestTrace
