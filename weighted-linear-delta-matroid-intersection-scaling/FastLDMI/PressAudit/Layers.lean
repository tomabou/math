import FastLDMI.PressAudit.Leaf
import FastLDMI.PressAudit.Rows
import FastLDMI.Global.Press.Main

/-! Both installed stages and their common guarded normalization. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [DecidableEq U] [DecidableEq V] [DecidableEq H] [Field K] [DecidableEq K]

def layers (e : Axis U) (v : Axis V) (D : Press.Layout V U)
    (k : V) (s : Slots V) (q : V → ℤ) (a l : ℤ) (m : Heavy.Machine V K)
    (c : Program V H K) (g : V → K) := do
  let η ← normalize v k c m l g
  let z ← charge (Press.compile e D k s q a l m η false)
  let y ← charge (Press.compile e D k s q a l m η true)
  charge (Pulse.join z y)

theorem layers_ok (e : Axis U) (v : Axis V) (D : Press.Layout V U)
    (k : V) (s : Slots V) (q : V → ℤ) (a l : ℤ) {m : Heavy.Machine V K}
    {c : Program V H K} (h : Operates c m) (g : V → K) :
    layers e v D k s q a l m c g = charge (Press.install e v D k s q a l m g) := by
  simp only [layers,normalize_ok v k h]
  rfl

variable [Fintype V] [Fintype U] [Fintype W] [DecidableEq W]

theorem compiled_stage (e : Axis U) (D : Press.Layout V U) (k : V) (s : Slots V)
    (q : V → ℤ) (a l : ℤ) {m : Heavy.Machine V K} {c : Program V H K}
    (h : Operates c m) (η : V → K) (δ : Bool) :
    Runs W (Press.compile e D k s q a l m η δ).val := by
  rw [Press.compile_val]
  exact runs (visit_ok D k h η δ) (core_outside D k m η δ)

theorem pair_runs (e : Axis U) (v : Axis V) (D : Press.Layout V U) (k : V)
    (s : Slots V) (q : V → ℤ) (a l : ℤ) {m : Heavy.Machine V K} (h : Installed m)
    (g : V → K) :
    let t := (Press.install e v D k s q a l m g).val
    Runs W t.1 ∧ Runs W t.2 := by
  obtain ⟨c,g₀⟩ := h
  let η := (Press.normalize v k m l g).val
  exact ⟨compiled_stage e D k s q a l g₀ η false,compiled_stage e D k s q a l g₀ η true⟩

end
end FastLDMI.PressAudit
