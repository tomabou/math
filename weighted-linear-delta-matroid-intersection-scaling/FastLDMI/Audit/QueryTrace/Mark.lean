import FastLDMI.Audit.QueryTrace.Tape

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

/-- A selected entry performs the three array reads, in order. The
returned function handle is immediately applied to the current bitmap. -/
def mark (e m : V → V) (w : Writers V) (D : Finset V) (i : V) (b : V → Bool) :
    Run V (V → Bool) :=
  let p := (bit D i).act
  let pre := scalar (p.events ++ [.store,.load,.branch])
  if p.value then
    let y := (read e i).act
    let u := (read m y.value).act
    let g := (read w u.value).act
    let hits := scalar (y.events ++ [.store] ++ u.events ++ [.store] ++ g.events ++ [.store])
    ⟨(g.value y.value b).val,pre ++ hits ++ [.mark u.value y.value b]⟩
  else ⟨b,pre ++ scalar [.load]⟩

theorem mark_cost (w : Writers V) (u i : V) (b : V → Bool) :
    units w [.mark u i b] = (w u i b).time := Nat.add_zero _

theorem mark_exact (e m : V → V) (w : Writers V) (D : Finset V) (i : V) (b : V → Bool) :
    Exact w (mark e m w D i b) (Spoke.enlist e m w D i b) := by
  by_cases h : i ∈ D
  · simp only [Exact,mark,Spoke.enlist,Pulse.bind_time,Pulse.bind_val,Pulse.test_time,
      Pulse.test_val,bit,HarvestTrace.read,Pulse.bit,Pulse.read,decide_eq_true_eq,h,if_true,units_append,
      units_scalar,List.length_append,List.length_cons,List.length_nil,mark_cost]
    constructor
    · trivial
    · omega
  simp [Exact,mark,Spoke.enlist,bit,Pulse.bit,Pulse.test_time,Pulse.test_val,h,
    units_append,units_scalar]

theorem mark_sites (e m : V → V) (w : Writers V) (D : Finset V) (i : V) (b : V → Bool) :
    addresses (mark e m w D i b).path = if i ∈ D then [(m (e i),e i)] else [] := by
  by_cases h : i ∈ D <;>
    simp [mark,bit,HarvestTrace.read,h,addresses_append,addresses_scalar]
  rfl

end
end FastLDMI.Audit.QueryTrace
