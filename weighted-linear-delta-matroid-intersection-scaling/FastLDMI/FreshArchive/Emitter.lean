import FastLDMI.FreshArchive.Accept
import FastLDMI.Global.Slate.Packet

/-! Specialize the replacement to actual packet publication and both stored stages. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit
variable [Field K] [DecidableEq V] [DecidableEq W]

def emitAt (v : Axis V) (ω : Axis W) (solver : Slate.Solver K)
    (p : Slate.Plan V W K) (D : List (W → K)) (s : Slate.Register V W K) := do
  let _ ← charge (Pulse.ref p.n)
  let f ← charge (Pulse.ref p.sizes)
  let w ← charge (Pulse.ref p.sheet)
  let x ← charge (Pulse.ref w.x)
  let q ← charge (Pulse.ref x.q)
  let h ← charge (Pulse.ref p.root)
  let Z ← charge (Slate.load v q h f s)
  let t ← accept (Slate.fin p.n) v ω (solver p.n) w D Z
  charge (Slate.insertGift p s t)

theorem emitAt_ok (v : Axis V) (ω : Axis W) (solver : Slate.Solver K)
    (p : Slate.Plan V W K) (D : List (W → K)) (s : Slate.Register V W K) :
    emitAt v ω solver p D s = charge (Slate.emitAt v ω solver p D s) := by
  simp only [emitAt,accept_ok]
  rfl

def emitter (v : Axis V) (ω : Axis W) (solver : Slate.Solver K)
    (t : Feed.Packet (Slate.Plan V W K) W K) (s : Slate.Register V W K) := do
  let p ← charge (Pulse.fst t)
  let D ← charge (Pulse.snd t)
  emitAt v ω solver p D s

theorem emitter_ok (v : Axis V) (ω : Axis W) (solver : Slate.Solver K)
    (t : Feed.Packet (Slate.Plan V W K) W K) (s : Slate.Register V W K) :
    emitter v ω solver t s = charge (Slate.emitter v ω solver t s) := by
  simp only [emitter,emitAt_ok]
  rfl

variable [Fintype V] [Fintype W] [Fintype R] [DecidableEq R] [DecidableEq K]

/-- The emitted stage has a certified implementation. The same holds
for the rollback stage in the register just written. -/
def Registered (R : Type) [DecidableEq R] (p : Slate.Plan V W K)
    (z : Delivery.Stage W K × Slate.Register V W K) :=
  Runs R z.1 ∧ ∃ it t, z.2 p.root p.n = some it ∧ it.pair = some (z.1,t) ∧ Runs R t

theorem registered (v : Axis V) (ω : Axis W) (n : ℕ)
    (t : Feed.Packet (Slate.Plan V W K) W K) (s : Slate.Register V W K) :
    Registered R t.1 (emitter v ω (fun _ => Falcon.solve n) t s).value := by
  obtain ⟨p,D⟩ := t
  let Z := (Slate.load v p.sheet.x.q p.root p.sizes s).val
  let y := (accept (Slate.fin p.n) v ω (Falcon.solve n) p.sheet D Z).value
  obtain ⟨_,u,d⟩ := solved (R := R) (Slate.fin p.n) v ω p.sheet D Z n
  change Registered R p (Slate.insertGift p s y).val
  rw [(Slate.insertGift_ok p s y).1]
  refine ⟨u,Slate.save y,y.down,?_,rfl,d⟩
  simp [Slate.change]

end
end FastLDMI.FreshArchive
