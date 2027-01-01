import FastLDMI.Execution.Rows.Entries

/-! # Proof annotations on the stored list and its columns -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual
variable {V W K : Type} [DecidableEq V] {v : Axis V}

abbrev Key (v : Axis V) (W K : Type) := {a : Entry V W K // Serves v a.n}

def slot (b : Key v W K) : Fin (v.len+1) :=
  ⟨b.1.n,Nat.lt_succ_of_le (serves_iff.mp b.2)⟩

theorem slot_value (b : Key v W K) : (slot b).val = b.1.n := rfl

theorem annotate {s : Script V W K} (h : ∀ a ∈ s, Serves v a.n) :
    ∃ t : List (Key v W K), t.map Subtype.val = s := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons b l ih =>
    obtain ⟨t,rfl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨⟨b,h _ List.mem_cons_self⟩::t,rfl⟩

end
end FastLDMI.Global.Slate.Rows

