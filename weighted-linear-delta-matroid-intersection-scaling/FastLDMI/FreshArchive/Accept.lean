import FastLDMI.FreshArchive.Issue
import FastLDMI.PressAudit.Delivered

/-! An independently initialized archive on every acceptance, even for a reused sheet. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit
variable [Field K] [DecidableEq U] [DecidableEq V] [DecidableEq W]

def accept (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (w : Clay.Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) := do
  let _ ← charge (Pulse.ref w.k)
  let _ ← charge (Pulse.ref w.e)
  let _ ← charge (Pulse.ref w.ind)
  let _ ← charge (Pulse.ref w.k)
  let _ ← charge (Pulse.ref w.b)
  let _ ← charge (Pulse.ref w.x)
  let _ ← charge (Pulse.ref w.x.m)
  let _ ← charge (Pulse.ref w.x.q)
  let _ ← charge (Pulse.ref w.φ)
  let _ ← charge (Pulse.ref w.len)
  let _ ← charge (Pulse.ref w.sons)
  let _ ← charge (Pulse.ref w.side)
  let _ ← charge (Pulse.ref w.pool)
  let _ ← charge (Pulse.ref w.live)
  let _ ← charge (Pulse.ref w.back)
  issue a v ω solver w D Z

theorem accept_ok (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (w : Clay.Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) :
    accept a v ω solver w D Z = charge (Clay.accept a v ω solver w D Z) := by
  rw [accept,issue_ok]
  rfl

variable [Fintype U] [Fintype W] [Fintype R] [DecidableEq R] [DecidableEq K]

theorem solved (a : Axis U) (v : Axis V) (ω : Axis W)
    (w : Clay.Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) (n : ℕ) :
    let r := accept a v ω (Falcon.solve n) w D Z
    r = charge (Clay.accept a v ω (Falcon.solve n) w D Z) ∧
    Runs R r.value.up ∧ Runs R r.value.down := by
  dsimp only
  rw [accept_ok]
  exact ⟨rfl,accepted a v ω w n D Z⟩

end
end FastLDMI.FreshArchive
