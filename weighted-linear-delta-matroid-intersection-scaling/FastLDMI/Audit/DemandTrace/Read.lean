import FastLDMI.Audit.DemandTrace.CellCost
import FastLDMI.Global.Cache.Read

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {V W A K : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Field K] [DecidableEq K]

/-- The physical coordinates of each pair of axes are fetched before
loading the scalar from the corresponding row and column. -/
def face (q : Passage.Device V W) (A : Matrix W W K) : Replay (Cache.face q A) := by
  unfold Cache.face Pulse.fill
  refine link (tab q.c.v (fun i => tab q.c.v ?_)) ?_
  · intro j
    exact link (read q.c.d.real i) fun y =>
      link (read q.c.d.real j) fun z => cell A y z
  exact fun r => reference (Matrix.of r)

def readout (q : Passage.Device V W) (h : V) (X : Store V K) (x : Cache.Memory V W K) :
    Replay (Cache.readout q h X x) := by
  refine link (second x) ?_
  intro y
  refine link (second y) ?_
  intro z
  refine link (first z) ?_
  intro o
  refine link (second z) ?_
  intro a
  refine link (first a) ?_
  intro B
  refine link (face q B) ?_
  intro r
  refine link (reference X.toBed) ?_
  intro b
  refine link (reference b.m) ?_
  intro m
  refine link (reference b.q) ?_
  intro s
  refine link (number q.c.v m) ?_
  intro u
  refine link (load q.c.v s h u o) ?_
  intro c
  exact pair r c

theorem face_time (q : Passage.Device V W) (A : Matrix W W K) :
    (Cache.face q A).time = 6+q.c.v.len*(8+q.c.v.len*19) := by
  unfold Cache.face Pulse.fill
  rw [Pulse.bind_time,Pulse.ref_time,tab_time q.c.v (k:=4+q.c.v.len*(15+4))]
  · ring
  intro i
  exact tab_time q.c.v (k:=15) (fun _ => rfl)

def readTime (v : Axis V) := 61 + v.len*65 + v.len*v.len*19

theorem readout_time (q : Passage.Device V W) (h : V) (X : Store V K)
    (x : Cache.Memory V W K) :
    (Cache.readout q h X x).time = readTime q.c.v := by
  simp only [Cache.readout,Pulse.bind_time,Pulse.ref_time,Pulse.fst,Pulse.snd,
    Pulse.join,face_time,load_time,number_time,readTime]
  ring

end
end FastLDMI.Audit.DemandTrace
