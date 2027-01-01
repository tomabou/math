import FastLDMI.Audit.MarkedTrace.Order

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

/-- No scalar or procedure event can be used for both costs. -/
abbrev Billed (T I K : Type) := Σ A : Type, Routine T I K A

def primitive : Item T I K → Option Steps.Event
  | .step e => some e
  | .call _ => none

def billed : Item T I K → Option (Billed T I K)
  | .step _ => none
  | .call r => some ⟨_,r⟩

def scalar (p : Path T I K) : List Steps.Event := p.filterMap primitive

def calls (p : Path T I K) : List (Billed T I K) := p.filterMap billed

def time (c : Marked.Controller T I K) (u : Billed T I K) : ℕ :=
  (perform c u.2).time

theorem census (p : Path T I K) : order p = (calls p).map (fun u => kind u.2) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    cases e <;> simp [calls,order,billed,label] at ih ⊢ <;> assumption

theorem split_bill (c : Marked.Controller T I K) (p : Path T I K) :
    units c p = (scalar p).length + ((calls p).map (time c)).sum := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    cases e <;> simp only [units,scalar,calls,List.filterMap_cons,List.map_cons,List.sum_cons,
      List.length_cons,primitive,billed,ticks,time] at ih ⊢ <;> omega

theorem exact_bill (c : Marked.Controller T I K) (r : Run T I K A) (p : Pulse A)
    (h : Exact c r p) :
    r.value = p.val ∧ p.time = (scalar r.path).length + ((calls r.path).map (time c)).sum :=
  ⟨h.1,h.2.symm.trans (split_bill c r.path)⟩

end
end FastLDMI.Audit.MarkedTrace
