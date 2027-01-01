import FastLDMI.Audit.QueryTrace.Routine

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

variable (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I)) (x : Input T I K)
    (a : Answer T I)

/-- Recover the constant in the original relation by counting the
projection, pairing and control instructions actually emitted. -/
theorem fixed_operations :
    let m := EmitWire.install tt ll x.1 x.2.1
    let p := EmitWire.tips ll x.1 K a.2
    let e := Platter.extract ll (job ll x a)
    let f := EmitWire.finish tt ii a.1 e.val
    (feed tt ll x).events.length + units x.2.2.1.2 (settle tt ii ll x a).path =
      m.time + p.time + e.time + f.time + 38 := by
  dsimp only
  rw [(feed_exact tt ll x).2,(settle_exact tt ii ll x a).2]
  omega

theorem finish_gain :
    let y := (settle tt ii ll x a).value
    y.1 = a.1 ∧ y.2.2 = a.1.card / 2 := by
  dsimp only
  rw [(settle_exact tt ii ll x a).1,EmitWire.finish_val]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Audit.QueryTrace
