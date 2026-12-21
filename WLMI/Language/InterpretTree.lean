import WLMI.Language.Instructions
import WLMI.Language.Clock

/-! # A direct, interruptible interpreter for field-independent syntax -/
noncomputable section
namespace WLMI.Twin
open Model Model.Log

variable {K : Type u} [Field K] [DecidableEq K]

def Tree.schedule : Tree → Value K → Log (Value K)
  | .atom a, x => pay a.ticks fun _ => done (a.apply x)
  | .seq c d, x => bind (c.schedule x) d.schedule
  | .pair c d, x => bind (c.schedule x) fun y =>
    bind (d.schedule x) fun z => pay 1 fun _ => done (.prod y z)
  | .branch c a b, x => bind (c.schedule x) fun t => pay 1 fun _ =>
    if t.flag then a.schedule x else b.schedule x
  | .option c a b, x => bind (c.schedule x) fun t => pay 2 fun _ =>
    match t.maybe with
    | none => a.schedule x
    | some y => b.schedule (.prod x y)
  | .sum c a b, x => bind (c.schedule x) fun t => pay 2 fun _ =>
    match t.out with
    | .inl y => a.schedule (.prod x y)
    | .inr z => b.schedule (.prod x z)
  | .table n c, x =>
    bind (fill n (fun i => c.schedule (.prod x (.nat i.val)))) fun ys => done (.array ys)
  | .stream n init c, x => bind (init.schedule x) fun y => pay 1 fun _ =>
    bind (Log.stream (fun v => bind (c.schedule (.prod x v)) fun p => done (p.fst,p.snd)) n y)
      fun ys => done (.array ys)
  | .fold n init c, x => pay 1 fun _ =>
    Log.fold (n:=n) (fun i y => c.schedule (.prod x (.prod (.nat i.val) y)))
      (init.schedule x)
  | .unwind s init c, x => bind (s.schedule x) fun w =>
    bind (init.schedule x) fun y => pay 1 fun _ =>
    Log.unwind (fun u us v => c.schedule (.prod x (.prod u (.prod (.stack us) v)))) w.items y
  | .repeatUntil n init c, x => bind (init.schedule x) fun y => pay 1 fun _ =>
    bind (repeatLog (fun v => bind (c.schedule (.prod x v)) fun p => done p.out) n y)
      fun z => done (Value.ofOption z)
  | .alarm fuel c, x => pay 2 fun _ =>
    bind (watch fuel (c.schedule x)) fun z => done (Value.ofOption z)

end WLMI.Twin
