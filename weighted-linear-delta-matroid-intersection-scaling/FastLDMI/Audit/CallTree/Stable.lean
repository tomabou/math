import FastLDMI.Audit.CallTree.Machine

/-! # All invoked tasks of a covered machine are deterministic -/

namespace FastLDMI.CallTree
open Global Numeric Numeric.Machine Numeric.Dispatch Tier
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3600

variable {K I : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I] {t m : ℕ}
  {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices}


theorem command_stable (h : Covered p v k) (b : HeapTree t m)
    (x : Runtime (Fin t) I K (Fin m)) (q : Request (Fin t) (Fin m)) :
    (commandPlan p b x q).Stable := by
  cases q with
  | reset =>
    exact ⟨⟨trivial,fun _ => trivial⟩,fun _ =>
      ⟨trivial,fun _ =>
        ⟨⟨trivial,fun _ => ⟨trivial,fun _ => ⟨h.major.build_det,fun _ => trivial⟩⟩⟩,trivial⟩⟩⟩
  | watch => exact fun _ => ⟨h.major.watch_det _,fun _ => trivial⟩
  | batch => exact fun _ => ⟨h.major.batch_det _,fun _ => trivial⟩
  | maximum | consume => exact ⟨trivial,fun _ => trivial⟩
  | prepare =>
    exact ⟨Tier.Tail.unique p.cfg p.pricer x.digits p.base p.power,fun _ => trivial⟩
  | release => exact fun _ => ⟨trivial,⟨trivial,fun _ => trivial⟩⟩
  | sizes => exact ⟨h.widths.sizes_det,fun _ => trivial⟩
  | width =>
    exact ⟨⟨h.widths.individual_det,fun z => h.widths.trial_det z⟩,fun _ => trivial⟩
  | raise =>
    exact ⟨⟨h.moves.advance_det,fun _ => trivial⟩,fun z =>
      ⟨fun _ => ⟨h.moves.high_det,fun _ => trivial⟩,⟨h.moves.low_det z,fun _ => trivial⟩⟩⟩
  | align => trivial

theorem machine_stable (h : Covered p v k) (b : HeapTree t m)
    (x : Runtime (Fin t) I K (Fin m)) (q : Request (Fin t) (Fin m)) :
    (machinePlan p b x q).Stable :=
  ⟨trivial,fun r => command_stable h b r q⟩

end
end FastLDMI.CallTree
