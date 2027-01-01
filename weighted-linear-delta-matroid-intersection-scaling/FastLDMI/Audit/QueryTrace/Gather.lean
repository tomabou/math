import FastLDMI.Audit.QueryTrace.Feed

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

variable (ll : Axis (Axes T I)) (x : Input T I K) (a : Answer T I)

/-- The two observed results are a live local holding the terminal
mask and the argument of the resolver. Only the latter pair needs to
be constructed in the program. -/
def gather : Steps.Evaluation (Finset T × Job T I) :=
  let t := (first a).act
  let d := (second a).act
  let s := (first x).act
  let z := (tips ll s.value K d.value).act
  let j := (second x).act
  let y := (second j.value).act
  let w := (first y.value).act
  let arg := (pair w.value z.value).act
  ⟨(t.value,arg.value),t.events ++ d.events ++ s.events ++ [.jump] ++ z.events ++
    j.events ++ y.events ++ w.events ++ arg.events ++ [.jump]⟩

theorem gather_exact :
    let z := EmitWire.tips ll x.1 K a.2
    (gather ll x a).Emits (a.1,x.2.2.1,z.val) (7 + z.time + 11) := by
  have h := (tips ll x.1 K a.2).ok
  simp only [Steps.Evaluation.Emits,gather,first,second,pair,List.length_append,
    List.length_cons,List.length_nil,h.1,h.2]
  exact ⟨by trivial,by trivial⟩

end
end FastLDMI.Audit.QueryTrace
