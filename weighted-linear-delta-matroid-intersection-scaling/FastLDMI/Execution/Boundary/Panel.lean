import FastLDMI.Execution.Boundary.Install

/-! # Parameter passing for the maximum, release, single and marked requests -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

def panel (k : Choice) (a : I → ℤ) (x : Archive m i K) : Script p (Archive m i K) := do
  let l ← slot x.active
  let b ← slot x.price
  let c ← slot x.marks
  let f ← slot x.snap
  let w ← weights p a c
  let q ← invoke (.search k l b w f)
  install p x q

def original (k : Choice) (a : I → ℤ) (x : Archive m i K) : Pulse (Archive m i K) :=
  match k with
  | .maximum => Maximum.run p.cfg a x
  | .release => p.cfg.full a false x
  | .single => (DTree.Admission.clean p.cfg).full a true x
  | .depthZero => Tail.openAt p.cfg a true 0 x

theorem panel_eq (k : Choice) (a : I → ℤ) (x : Archive m i K) :
    Same (panel p k a x) (original p k a x) := by
  suffices s : Same (panel p k a x) (do
      let l ← Pulse.ref x.active
      let b ← Pulse.ref x.price
      let c ← Pulse.ref x.marks
      let f ← Pulse.ref x.snap
      let w ← Flux.weights p.cfg.right a c
      let q ← run p (.search k l b w f)
      Tier.Panel.install p.cfg.left x q) by
    cases k <;> exact s
  unfold panel
  iterate 4
    refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (weights_eq _ _ _) fun _ => ?_
  refine Same.seq (Same.invoke _) fun _ => ?_
  exact install_eq _ _ _

end
end FastLDMI.Boundary
