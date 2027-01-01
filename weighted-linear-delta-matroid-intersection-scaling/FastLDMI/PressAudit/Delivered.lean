import FastLDMI.PressAudit.Archive
import FastLDMI.PressAudit.Layers

/-! Coverage for the machinery invoked by Clay.accept on the result of Slate.route. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [Field K] [DecidableEq K] [DecidableEq U] [Fintype U]

theorem consulted (a : Axis U) (v : Axis V) (w : Clay.Sheet V U W K)
    (n : ℕ) (Z : V → Spoke.Cell V K) (D : List (W → K)) :
    Installed (Clay.consult a v w (Falcon.solve n) Z D).val.device := by
  simp only [Clay.consult,Pulse.bind_val,Pulse.ref_val]
  apply installed

variable {R : Type} [Fintype W] [DecidableEq W] [DecidableEq V] [Fintype R] [DecidableEq R]

theorem imprinted (a : Axis U) (v : Axis V) (ω : Axis W) (w : Clay.Sheet V U W K)
    (Z : V → Spoke.Cell V K) (t : Clay.Trial U K) (h : Installed t.device) :
    let y := (Clay.imprint a v ω w Z t).val
    Runs R y.up ∧ Runs R y.down := by
  let F := (Clay.allocate w.live w.back w.pool t.device).val
  let α := w.x.q (w.e w.k)
  exact pair_runs ω a F w.k t.slots t.rates α w.len h t.probe

theorem accepted (a : Axis U) (v : Axis V) (ω : Axis W) (w : Clay.Sheet V U W K)
    (n : ℕ) (D : List (W → K)) (Z : V → Spoke.Cell V K) :
    let y := (Clay.accept a v ω (Falcon.solve n) w D Z).val
    Runs R y.up ∧ Runs R y.down := by
  simp only [Clay.accept,Pulse.bind_val]
  exact imprinted a v ω w Z (Clay.consult a v w (Falcon.solve n) Z D).val
    (consulted a v w n Z D)

/-- Actual route, archive construction and circuit installation. `Runs`
covers every right-hand side on the chosen axis, in both directions. -/
theorem delivered (R : Type) [Fintype R] [DecidableEq R]
    (v : Axis V) (ω : Axis W) (a : Axis U) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Arbor.Bed V K) (φ : V → K) (L : ℤ)
    (e : U → V) (z : U) (l : List V) (j : V) (g : ℕ) :
    let r := Archive.route v ω a d C h x φ L e z l j g
    let t := Slate.route v ω a d C h x φ L e z l j g
    r.value.sheet = t.val ∧ r.cost = t.time ∧
    ∀ n D Z, let b := Archive.accept a v ω (Falcon.solve n) r.value D Z
             b = Clay.accept a v ω (Falcon.solve n) t.val D Z ∧
             Runs R b.val.up ∧ Runs R b.val.down := by
  obtain ⟨e₀,t₀,c⟩ := Archive.routed v ω a d C h x φ L e z l j g
  refine ⟨e₀,t₀,fun n D Z => ?_⟩
  dsimp only
  rw [c]
  exact ⟨rfl,accepted a v ω _ n D Z⟩

end
end FastLDMI.PressAudit
