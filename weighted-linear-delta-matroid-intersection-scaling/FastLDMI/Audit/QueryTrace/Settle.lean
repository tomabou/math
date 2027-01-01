import FastLDMI.Audit.QueryTrace.Gather
import FastLDMI.Audit.QueryTrace.Finish
import FastLDMI.Audit.QueryTrace.Extract

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

variable (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I)) (x : Input T I K)
    (a : Answer T I)

/-- Return from the ordinary search, recover the actual chosen pairs,
read the gain, and return to the outer search handler. -/
def settle : Run (Axes T I) (Batch.Result T I) :=
  let b := gather ll x a
  let u := extract ll b.value.2
  let z := (finish tt ii b.value.1 u.value).act
  ⟨z.value,scalar b.events ++ u.path ++ scalar ([.jump] ++ z.events ++ [.jump])⟩

def job : Job T I := (x.2.2.1,(EmitWire.tips ll x.1 K a.2).val)

theorem settle_sites :
    addresses (settle tt ii ll x a).path =
      ((ll.indices.filter (fun i => decide (i ∈ (job ll x a).2))).reverse).map
        (fun i => (x.2.2.1.1 i,i)) := by
  simp only [settle,addresses_append,addresses_scalar,List.nil_append,List.append_nil,
    (gather_exact ll x a).1,extract_sites,job]

theorem settle_exact :
    let p := EmitWire.tips ll x.1 K a.2
    let q := Platter.extract ll (job ll x a)
    let f := EmitWire.finish tt ii a.1 q.val
    (settle tt ii ll x a).value = f.val ∧
      units x.2.2.1.2 (settle tt ii ll x a).path =
       7 + p.time + 11 + q.time + 1 + f.time + 1 := by
  have b := gather_exact ll x a
  have e := extract_exact ll (job ll x a)
  have u := (finish tt ii (gather ll x a).value.1
    (extract ll (gather ll x a).value.2).value).ok
  dsimp only [job] at e
  simp only [settle,units_append,units_scalar,List.length_append,List.length_cons,
    List.length_nil,u.1,u.2,job]
  simp only [b.1,b.2,e.1,e.2]
  exact ⟨trivial,by omega⟩

end
end FastLDMI.Audit.QueryTrace
