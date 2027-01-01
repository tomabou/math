import FastLDMI.Tier.Maximum.Main
import FastLDMI.DTree.Admission.Profile

/-! # The coefficient for the maximum call has at most one logarithm -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Envelope

def multiplier (T' C D ε : ℝ) :=
  (Blocking.Fixed.rate T' C D ε + 1) * 3

theorem profile (real : MM.Realizes g₀ ε S T' C D) (p : 0 < N) :
    Profile (rate T' C D ε N) N 1 (multiplier T' C D ε) ε := by
  have q := (Profile.ceil p (Blocking.Fixed.rate_pos real).le real.positive.le).times
    ((Profile.bit N).plus (Profile.fixed 1 N) p) p
  norm_num [multiplier,rate,TimeSplit.factor] at q ⊢
  exact q

theorem available {cfg : Panel.Solver T I K}
    (size : Service.Size cfg.both.len N cfg.threshold d)
    (real : MM.Realizes cfg.fast ε S T' C D) :
    Budget cfg.fast ε S T' C D cfg.both.len N cfg.threshold d
      (DTree.Admission.price C D ε N + rate T' C D ε N) :=
  ⟨size,real,Nat.le_add_left ..,Nat.le_add_right ..⟩

end
end FastLDMI.Tier.Maximum
