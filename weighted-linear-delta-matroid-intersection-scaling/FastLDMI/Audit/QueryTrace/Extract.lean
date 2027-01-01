import FastLDMI.Audit.QueryTrace.Marks

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

/-- Preparing the addresses and the empty bitmap, running the selected
writers, and copying the returned bits into the final output mask. -/
def extract (v : Axis V) (r : Platter.Cache V × Finset V) : Run V (Finset V) :=
  let j := (first r).act
  let m := (first j.value).act
  let w := (second j.value).act
  let d := (second r).act
  let a := (tab v reference).act
  let y := (tab v fun _ => literal false).act
  let b := marks a.value m.value w.value d.value y.value v.indices
  let finish := (mask v (read b.value)).act
  let start := j.events ++ [.store] ++ m.events ++ [.store] ++ w.events ++ [.store] ++
    d.events ++ [.store] ++ a.events ++ [.store] ++ y.events ++ [.store]
  ⟨finish.value,scalar start ++ b.path ++ scalar ([.store] ++ finish.events)⟩

theorem extract_sites (v : Axis V) (r : Platter.Cache V × Finset V) :
    addresses (extract v r).path =
      ((v.indices.filter (fun i => decide (i ∈ r.2))).reverse).map (fun i => (r.1.1 i,i)) := by
  simp only [extract,addresses_append,addresses_scalar,List.nil_append,List.append_nil,
    marks_sites,(tab v reference).ok.1,Pulse.tab_val,Pulse.ref_val,first,second]

theorem extract_exact (v : Axis V) (r : Platter.Cache V × Finset V) :
    Exact r.1.2 (extract v r) (Platter.extract v r) := by
  let a := tab v reference
  let y := tab v (fun _ => literal false)
  let b := marks_exact a.act.value r.1.1 r.1.2 r.2 y.act.value v.indices
  let q := mask v (read (marks a.act.value r.1.1 r.1.2 r.2 y.act.value v.indices).value)
  have pa := a.ok
  have py := y.ok
  have pq := q.ok
  dsimp only [q,a,y] at b pq pa py
  simp only [Exact,extract,units_append,units_scalar,List.length_append,List.length_cons,
    List.length_nil,Platter.extract,Pulse.bind_time,Pulse.bind_val,first,second,Pulse.fst,
    Pulse.snd,pq.1,pq.2,b.1,b.2,Spoke.enlistAll]
  simp only [pa.1,pa.2,py.1,py.2]
  exact ⟨by trivial,by omega⟩

end
end FastLDMI.Audit.QueryTrace
