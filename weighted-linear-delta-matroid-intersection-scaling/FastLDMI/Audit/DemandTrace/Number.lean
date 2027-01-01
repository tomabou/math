import FastLDMI.Global.Slate.Count
import FastLDMI.Audit.Harvest.Roll
import FastLDMI.Audit.RootCounters.Tally

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {V W A K : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Field K] [DecidableEq K]

def grow (i : V) (x : V → ℕ) : Replay (Slate.grow i x) :=
  link (read x i) fun y =>
  link (plus y 1) fun v =>
  put x i v

/-- Clear every entry before the list of increments. -/
def number (v : Axis V) (m : V → V) : Replay (Slate.number v v.indices m) :=
  link (tab v (fun _ => literal 0)) fun z =>
  roll v.indices (read m) z grow

theorem number_time (v : Axis V) (m : V → V) :
    (Slate.number v v.indices m).time = 8 + v.len*26 := by
  rw [← RootCounters.tally_eq,RootCounters.tally_size]

/-- The directory lookup below always addresses one of the first
v.len+1 columns, even for a cache unrelated to the forest. -/
theorem addressable (v : Axis V) (m : V → V) (i : V) :
    (number v m).act.value i ≤ v.len := by
  rw [(number v m).ok.1,← RootCounters.tally_eq]
  exact (RootCounters.tally_safe v m (le_refl _)).2 i

theorem tab_time (v : Axis V) {p : V → Pulse A} {k : ℕ}
    (t : ∀ i, (p i).time = k) :
    (Pulse.tab v p).time = 4 + v.len*(k+4) := by
  change 4 + Scan.Machine.Code.visits (fun i => (p i).time) v.indices = _
  rw [show (fun i => (p i).time) = fun _ => k from funext t,RootCounters.iter_cost]
  rfl

end
end FastLDMI.Audit.DemandTrace
