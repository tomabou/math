import FastLDMI.Audit.Field.Counter
import LDMI.Interface

/-! # Collect the supported indices by a scalar countdown -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open MM.Schur Audit.FieldCheck

def members (b : Flags n) : Result (List (Fin n)) :=
  let u := Counter.gatherDown b n le_rfl ⟨[],⟨0,rfl⟩⟩
  ⟨u.value.items,1+1+1+u.cost⟩

theorem members_spec (b : Flags n) :
    (members b).value = (gather b (List.finRange n)).value.items ∧
    (members b).cost = (gather b (List.finRange n)).cost := by
  obtain ⟨d,t⟩ := Counter.gather_spec b le_rfl ⟨[],⟨0,rfl⟩⟩
  obtain ⟨e,s⟩ := gather_spec b (List.finRange n)
  constructor
  · rw [e]
    change (Counter.gatherDown b n le_rfl ⟨[],⟨0,rfl⟩⟩).value.items = _
    rw [d,Counter.order_all,List.append_nil]
  · rw [s,List.length_finRange]
    change 1+1+1+(Counter.gatherDown b n le_rfl ⟨[],⟨0,rfl⟩⟩).cost = _
    rw [t]
    omega

end
end FastLDMI.Candidates
