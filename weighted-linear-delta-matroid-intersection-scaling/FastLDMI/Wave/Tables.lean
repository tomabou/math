import FastLDMI.Wave.Scan

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar


/-- Copy the top array of row references, or one scalar mask, touching
exactly one entry at each loop position. -/
def copy {X : Type} (o : Order I) (k : I) (u : I → X) (x : X) : Pulse (I → X) :=
  Pulse.tab o.axis fun i => do
    let d ← Pulse.equal o.axis i k
    Pulse.test d (fun _ => Pulse.ref x) (fun _ => Pulse.read u i)

def bits (o : Order I) (k : I) (u : Finset I) (a : Bool) : Pulse (Finset I) :=
  Pulse.mask o.axis fun i => do
    let d ← Pulse.equal o.axis i k
    Pulse.test d (fun _ => Pulse.ref a) (fun _ => Pulse.bit u i)

theorem copy_spec {X : Type} (o : Order I) (k : I) (u : I → X) (x : X) :
    (copy o k u x).val = Function.update u k x ∧
      (copy o k u x).time ≤ 20*(Fintype.card I+1) := by
  constructor
  · ext i
    by_cases d : i = k
    · subst i;simp [copy,Pulse.tab_val,Pulse.test_val,Pulse.equal]
    simp [copy,Pulse.tab_val,Pulse.test_val,Pulse.equal,d,Pulse.read]
  apply (Pulse.tab_le _ (n := 12) ?_).trans
  · rw [Axis.length_eq];omega
  intro i
  simp only [Pulse.bind_time,Pulse.equal,Pulse.test_time,Pulse.ref_time,Pulse.read]
  split <;> decide

theorem bits_spec (o : Order I) (k : I) (u : Finset I) (a : Bool) :
    (bits o k u a).val = step k (u.erase k) a ∧
      (bits o k u a).time ≤ 20*(Fintype.card I+1) := by
  constructor
  · ext i
    by_cases d : i = k
    · subst i;simp [bits,Pulse.mask_val,Axis.mem_bits,Pulse.equal,Pulse.test_val,mem_step]
    simp [bits,Pulse.mask_val,Axis.mem_bits,Pulse.test_val,Pulse.equal,d,Pulse.bit,mem_step]
  apply (Pulse.mask_le _ (n := 12) ?_).trans
  · rw [Axis.length_eq];omega
  intro i
  simp only [Pulse.bind_time,Pulse.equal,Pulse.test_time,Pulse.ref_time,Pulse.bit]
  split <;> decide

theorem step_spec (o : Order I) (d : k ∉ A) (a : Bool) : (bits o k A a).val = step k A a := by
  rw [(bits_spec ..).1,erase_eq_of_notMem d]

theorem unplug (o : Order I) (k : I) (J : Finset I) :
    (bits o k J false).val = J.erase k := by rw [(bits_spec ..).1];rfl


end
end FastLDMI.Wave
