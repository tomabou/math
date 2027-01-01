import FastLDMI.Audit.DemandTrace.Inquiry

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Device T I K n)
    (X : Store (Axes T I) K) (A : Square T I K)
    (z : Axes T I → Spoke.Cell (Axes T I) K) (live : Finset T) (g lim : ℕ)

def viewAt := Platter.Concrete.form c.settings (Pulse.tab c.settings.axis Platter.opposite).val X A z g

theorem solve_calls :
    let v := (viewAt c X A z g).val
    calls (solve c (X,A,z,live,g,lim)).path =
      [.form (Pulse.tab c.settings.axis Platter.opposite).val X A z g,
       .routine v.2.1 v.1 (args v live g)] := by
  simp only [solve,enter,calls_after,calls_chain,calls_local,query_calls,List.append_nil]
  rfl

theorem solve_result :
    let v := viewAt c X A z g
    let r := select c v.val live g
    (solve c (X,A,z,live,g,lim)).value = (Platter.report r.val).val ∧
      units c (solve c (X,A,z,live,g,lim)).path =
        81 + (Pulse.tab c.settings.axis Platter.opposite).time + v.time + r.time := by
  dsimp only
  obtain ⟨a,b⟩ := solve_exact c (X,A,z,live,g,lim)
  rw [a,b]
  clear a b
  simp only [Platter.Concrete.search,Pulse.bind_time,Pulse.bind_val,Pulse.fst,Pulse.snd,
    query_time c,report_time,select_value c]
  unfold viewAt select
  refine ⟨rfl,?_⟩
  omega

theorem solve_count :
    count (solve c (X,A,z,live,g,lim)).path =
      81 + (Pulse.tab c.settings.axis Platter.opposite).time := by
  have a := (solve_result c X A z live g lim).2
  rw [split,solve_calls] at a
  simp only [units,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,ticks,
    select,viewAt] at a
  omega

end
end FastLDMI.Audit.DemandTrace
