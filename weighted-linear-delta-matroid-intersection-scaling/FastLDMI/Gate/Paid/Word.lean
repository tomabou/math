import FastLDMI.Gate.Paid.Main
import FastLDMI.ServiceSteps.FineWord
import FastLDMI.ServiceSteps.Decode

/-! # Recovering the exact search operand which issued a routine

An entry can only arise from an expanded procedure. The phase decoder
identifies the batch case. Returning to its original word fixes the
operand, so that the readiness hypothesis applies to this precise call.
-/
namespace FastLDMI.Gate.Paid
open Global Global.Finder Global.Concrete CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open ServiceSteps Audit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {K : Type} {m i : ℕ} [Field K] [DecidableEq K]
local notation "T" => Tips m i
local notation "I" => Fin i

theorem marked_solve (s : Setup m i K) (z : ServiceSteps.Item m i K)
    {a : Slots (Axes T I)} {H : Finset (Axes T I)} {arg : DemandTrace.Arg T I K}
    (e : .entry (.routine a H arg) ∈ unwrap s z) :
    marker z = some .solve := by
  cases z with
  | procedure t =>
    cases t with
    | solve x => rfl
    | prepare x =>
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
      cases eq
      exact (prepare s.device x hb).elim
    | _ => simp only [unwrap,List.mem_singleton,reduceCtorEq] at e
  | _ => simp only [unwrap,List.mem_singleton,reduceCtorEq] at e

theorem classify_solve (u : Roster.Word m i K)
    (h : .solve ∈ ((Roster.classify u).bind visible).toList) :
    ∃ (α : I → ℤ) (x : Cache.Rig.Exposed T I K),
      u = .service (.batch α) (some (.solve x)) := by
  cases u with
  | service z v =>
    cases z with
    | rebuild | watch _ | prepare _ => cases v <;> cases h <;> rename_i bad <;> cases bad
    | batch α =>
      cases v with
      | none => cases h <;> rename_i bad <;> cases bad
      | some b =>
        cases b with
        | solve x => exact ⟨α,x,rfl⟩
        | _ => cases h <;> rename_i bad <;> cases bad
    | _ => cases h
  | _ => cases h

theorem origin (s : Setup m i K) (p : Bank m i K) (u : Roster.Word m i K)
    {a : Slots (Axes T I)} {H : Finset (Axes T I)} {arg : DemandTrace.Arg T I K}
    (e : .entry (.routine a H arg) ∈ (enterWord p s u).code) :
    ∃ (α : I → ℤ) (x : Cache.Rig.Exposed T I K),
      u = .service (.batch α) (some (.solve x)) := by
  rw [enter_eq] at e
  obtain ⟨z,hz,q⟩ := List.mem_flatMap.mp e
  apply classify_solve
  rw [← marker_word p s u]
  exact List.mem_filterMap.mpr ⟨z,hz,marked_solve s z q⟩

theorem word (s : Setup m i K) (p : Bank m i K) (u : Roster.Word m i K)
    (h : ∀ (α : I → ℤ) (x : Cache.Rig.Exposed T I K),
      u = .service (.batch α) (some (.solve x)) →
      Gate.ready s.device.settings s.device.terms s.device.pairs s.device.catalog s.device.width x) :
    ∀ a H arg, .entry (.routine a H arg) ∈ (enterWord p s u).code →
      ∃ y k, DemandTrace.request s.device a H arg y k := by
  intro a H arg e
  obtain ⟨α,x,rfl⟩ := origin s p u e
  apply solve s.device x (h α x rfl)
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
  cases eq
  exact hb

end
end FastLDMI.Gate.Paid
