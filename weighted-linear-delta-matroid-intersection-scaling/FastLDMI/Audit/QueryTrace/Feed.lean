import FastLDMI.Audit.QueryTrace.Build
import FastLDMI.Global.Finder.Batch
import FastLDMI.Platter.Resolve

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

abbrev Input (T I K : Type) := Batch.Plain T I K (Platter.Cache (Axes T I))
abbrev Search (T I K : Type) := Mat (Axes T (Axes T I)) K × Finset T × ℕ
abbrev Answer (T I : Type) := Finset T × Finset (Axes T I)
abbrev Job (T I : Type) := Platter.Cache (Axes T I) × Finset (Axes T I)

variable (tt : Axis T) (ll : Axis (Axes T I)) (x : Input T I K)

/-- Resolve the projections for install, execute it, then reopen the
retained input to fetch the search goal. The last jump enters the
ordinary search on the newly formed pair. -/
def feed : Steps.Evaluation (Search T I K) :=
  let s := (first x).act
  let p := (second x).act
  let b := (first p.value).act
  let z := (install tt ll s.value b.value).act
  let j := (second x).act
  let u := (second j.value).act
  let g := (second u.value).act
  let a := (pair z.value g.value).act
  ⟨a.value,s.events ++ p.events ++ b.events ++ [.jump] ++ z.events ++
    j.events ++ u.events ++ g.events ++ a.events ++ [.jump]⟩

theorem feed_exact :
    let z := EmitWire.install tt ll x.1 x.2.1
    (feed tt ll x).Emits (z.val,x.2.2.2) (7 + z.time + 11) := by
  have h := (install tt ll x.1 x.2.1).ok
  simp only [Steps.Evaluation.Emits,feed,first,second,pair,List.length_append,
    List.length_cons,List.length_nil,h.1,h.2]
  exact ⟨by trivial,by trivial⟩

end
end FastLDMI.Audit.QueryTrace
