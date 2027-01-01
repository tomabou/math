import FastLDMI.FreshArchive.Lineup
import FastLDMI.Global.Cache.Start
import FastLDMI.Global.Cache.Update

/-! Initialization and all revisions pass the same state through the same phases. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit
variable [Field K] [DecidableEq V] [DecidableEq W] [DecidableEq K]

def init (q : Passage.Device V W) (solver : Slate.Solver K) (T : Arbor.Store V K) (mate : V → V)
    (B : Matrix V V K) := do
  let pr ← charge (Cache.organize q T)
  let S ← charge (Pulse.fst pr)
  let w ← charge (Pulse.snd pr)
  let k ← charge (Slate.empty q.c.v false)
  let a ← charge (Cache.fresh q B)
  let y ← run true q solver mate k S a
  let z ← charge (Pulse.join w y)
  charge (Pulse.join S z)

theorem init_ok (q : Passage.Device V W) (solver : Slate.Solver K) (T : Arbor.Store V K) (mate : V → V)
    (B : Matrix V V K) :
    init q solver T mate B = charge (Cache.start q solver T mate B) := by
  unfold init Cache.start
  refine next_ok rfl (fun pr => ?_)
  refine next_ok rfl (fun S => ?_)
  refine next_ok rfl (fun w => ?_)
  refine next_ok rfl (fun k => ?_)
  refine next_ok rfl (fun a => ?_)
  refine next_ok (run_ok true q solver mate k S a) (fun y => ?_)
  refine next_ok rfl (fun z => ?_)
  rfl

def revise (q : Passage.Device V W) (solver : Slate.Solver K) (T' : Arbor.Store V K)
    (old new : V → V) (D : Finset V) (f : Cache.Shift V W K) (x : Cache.Memory V W K) := do
  let s ← charge (Pulse.fst x)
  let a ← charge (Pulse.snd x)
  let w ← charge (Pulse.fst a)
  let r ← charge (Pulse.snd a)
  let pr ← charge (Cache.organize q T')
  let t ← charge (Pulse.fst pr)
  let w' ← charge (Pulse.snd pr)
  let keep ← charge (Seek.run q.c.v D w t)
  let y ← run false q solver old keep s r
  let v ← charge (f y)
  let z ← run true q solver new keep t v
  let e ← charge (Pulse.join w' z)
  charge (Pulse.join t e)

theorem revise_ok (q : Passage.Device V W) (solver : Slate.Solver K) (T' : Arbor.Store V K)
    (old new : V → V) (D : Finset V) (f : Cache.Shift V W K) (x : Cache.Memory V W K) :
    revise q solver T' old new D f x = charge (Cache.revise q solver T' old new D f x) := by
  unfold revise Cache.revise
  refine next_ok rfl (fun s => ?_)
  refine next_ok rfl (fun a => ?_)
  refine next_ok rfl (fun w => ?_)
  refine next_ok rfl (fun r => ?_)
  refine next_ok rfl (fun pr => ?_)
  refine next_ok rfl (fun t => ?_)
  refine next_ok rfl (fun w' => ?_)
  refine next_ok rfl (fun keep => ?_)
  refine next_ok (run_ok false q solver old keep s r) (fun y => ?_)
  refine next_ok rfl (fun v => ?_)
  refine next_ok (run_ok true q solver new keep t v) (fun z => ?_)
  refine next_ok rfl (fun e => ?_)
  rfl

end
end FastLDMI.FreshArchive
