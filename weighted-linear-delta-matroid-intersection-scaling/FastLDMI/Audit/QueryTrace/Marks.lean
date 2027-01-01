import FastLDMI.Audit.QueryTrace.Mark

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

variable (e m : V → V) (w : Writers V) (D : Finset V) (x : V → Bool)

/-- The frame saves one point. Its continuation sees the updated
bitmap returned by the tail and uses it for the next selected point. -/
def marks : List V → Run V (V → Bool)
  | [] => ⟨x,scalar [.branch,.load,.jump]⟩
  | i :: l =>
    let y := (reference i).act
    let t := marks l
    let z := mark e m w D y.value t.value
    ⟨z.value,scalar ([.branch,.fetch,.load,.index] ++ y.events ++ [.store]) ++
      t.path ++ scalar [.store] ++ z.path⟩

theorem marks_exact (l : List V) :
    Exact w (marks e m w D x l)
      (Pulse.roll l Pulse.ref x (Spoke.enlist e m w D)) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    have r := mark_exact e m w D i
      (Pulse.roll l Pulse.ref x (Spoke.enlist e m w D)).val
    rw [marks,Pulse.roll]
    simp only [Exact,reference,units_append,units_scalar,List.length_append,
      List.length_cons,List.length_nil,ih.1,ih.2,Pulse.ref_time,Pulse.ref_val,r.1,r.2]
    exact ⟨trivial,trivial⟩

theorem marks_sites (l : List V) :
    addresses (marks e m w D x l).path =
      ((l.filter (fun i => decide (i ∈ D))).reverse).map (fun i => (m (e i),e i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ D <;>
      simp [marks,addresses_append,addresses_scalar,ih,mark_sites,reference,h]

end
end FastLDMI.Audit.QueryTrace
